-- Prove2me | Theorems.hex_59.hex_d6.Thm_Formalism_L2_KerInert_ISd_embV_smul
-- name    : Formalism.L2.KerInert.ISd.embV_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:47.012045+00:00
-- url     : https://prove2.me/theorems/59d6e945-9e77-5726-8dfe-a256e1b5def7
-- title:
--   ISd: emb V smul
-- statement:
--   The ISd construction uses the emb V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L259-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L259-L262

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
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

theorem Formalism.L2.KerInert.ISd.embV_smul (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (n : ℕ) (A : Matrix (Fin N') (Fin N) D.host.E) :
    embV D (tor0 D cc δ) ((n : D.host.E) • A) = n • embV D (tor0 D cc δ) A := by sorry
