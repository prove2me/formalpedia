-- Prove2me | Theorems.hex_75.hex_af.Thm_GlobalTheory_HL_CommInt_stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le
-- name    : GlobalTheory.HL.CommInt.stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:53:41.834894+00:00
-- url     : https://prove2.me/theorems/75afecba-9bf8-5618-89a1-c9d4a74f26f8
-- title:
--   Comm Int: stab L rel Index K0 ne zero of four mul add seven le
-- statement:
--   The Comm Int construction uses the stab L rel Index K0 ne zero of four mul add seven le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeStabiliserCommensurableIntegralPoints.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeStabiliserCommensurableIntegralPoints.lean#L10-L30

import Mathlib
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_71.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolume
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeMassEqFinprodLocal
import Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeStabiliserCommensurableIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HL
open scoped Pointwise Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CommInt

theorem GlobalTheory.HL.CommInt.stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig) (r k : ℕ) (G : GFrames A r k), 4 * r + 7 ≤ k → ∀ Λ : G.Lt, Submodule.IsLattice E Λ → (G.stabL Λ).relIndex G.K0 ≠ 0 ∧ G.K0.relIndex (G.stabL Λ) ≠ 0 := by sorry
