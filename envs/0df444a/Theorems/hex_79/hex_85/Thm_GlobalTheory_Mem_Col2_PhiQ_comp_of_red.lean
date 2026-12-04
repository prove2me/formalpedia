-- Prove2me | Theorems.hex_79.hex_85.Thm_GlobalTheory_Mem_Col2_PhiQ_comp_of_red
-- name    : GlobalTheory.Mem.Col2.PhiQ_comp_of_red
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:48:25.213477+00:00
-- url     : https://prove2.me/theorems/7985f872-58d8-500b-944e-66e008321ca5
-- title:
--   Col2: Phi Q comp of red
-- statement:
--   The Col2 construction uses the Phi Q comp of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/XiAtPenultimateEqXiCpl1.lean#L35-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/XiAtPenultimateEqXiCpl1.lean#L35-L69

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker

theorem GlobalTheory.Mem.Col2.PhiQ_comp_of_red {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
    (hq : ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r c' n' n : ℕ) (hc : c' = 0) (κ : GLint E n P)
    (hκ : TopStep.redGL n P κ = 1) (x : HomE E (n' + c') (n + 0)) :
    LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n (κ.1.toLinearMap ∘ₗ x) = LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n x := by sorry
