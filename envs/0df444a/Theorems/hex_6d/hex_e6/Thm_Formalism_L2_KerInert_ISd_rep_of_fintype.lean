-- Prove2me | Theorems.hex_6d.hex_e6.Thm_Formalism_L2_KerInert_ISd_rep_of_fintype
-- name    : Formalism.L2.KerInert.ISd.rep_of_fintype
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:13.380509+00:00
-- url     : https://prove2.me/theorems/6de6d52f-942d-52d9-9181-faabfb2e89b9
-- title:
--   ISd: rep of fintype
-- statement:
--   The ISd construction uses the rep of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L115-L122

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}

theorem Formalism.L2.KerInert.ISd.rep_of_fintype {Pt : VC D N N' → Prop} {G : VC D N N' → ℂ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (s : ι → VC D N N') (hc : ∀ i, Good lam (c i)) (hs : ∀ i, Pt (s i)) :
    Rep lam T Pt (fun z => ∑ i, c i * U D T (s i) G z) G := by sorry
