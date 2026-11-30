-- Prove2me | Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
-- name    : GlobalTheory.CompanionTheory.GrCech.res_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:15.652466+00:00
-- url     : https://prove2.me/theorems/7bbdb633-9c6e-53cf-9de4-ed6a0f33c916
-- title:
--   Gr Cech: res res
-- statement:
--   The Gr Cech construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L244-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L244-L247

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.GrCech.res_res (F : C ⥤ ModuleCat.{0} R) {U V W : ObjectProperty C} (h₁ : V ≤ U) (h₂ : W ≤ V) (n : ℕ) (c : HU F U n) :
    (resU F h₂).pull n ((resU F h₁).pull n c) = (resU F (h₂.trans h₁)).pull n c := by sorry
