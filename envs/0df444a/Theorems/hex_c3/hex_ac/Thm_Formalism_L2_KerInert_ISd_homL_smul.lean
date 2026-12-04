-- Prove2me | Theorems.hex_c3.hex_ac.Thm_Formalism_L2_KerInert_ISd_homL_smul
-- name    : Formalism.L2.KerInert.ISd.homL_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:44.943692+00:00
-- url     : https://prove2.me/theorems/c3ac9d78-a62c-553e-a016-d20eaf3f9709
-- title:
--   ISd: hom L smul
-- statement:
--   The ISd construction uses the hom L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L221-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L221-L240

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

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
variable {p : ℕ} {D : D7} {N N' : ℕ}

theorem Formalism.L2.KerInert.ISd.homL_smul {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (a b : ℕ)
    (ha : ∀ x ∈ L₁, (a : D.host.E) • x ∈ L) (hb : ∀ y ∈ L', (b : D.host.E) • y ∈ L₁')
    {A : Matrix (Fin N') (Fin N) D.host.E} (hA : A ∈ homL D L L') :
    ((a * b : ℕ) : D.host.E) • A ∈ homL D L₁ L₁' := by sorry
