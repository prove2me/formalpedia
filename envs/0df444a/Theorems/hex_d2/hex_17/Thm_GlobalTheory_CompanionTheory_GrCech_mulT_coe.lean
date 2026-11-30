-- Prove2me | Theorems.hex_d2.hex_17.Thm_GlobalTheory_CompanionTheory_GrCech_mulT_coe
-- name    : GlobalTheory.CompanionTheory.GrCech.mulT_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:16.012391+00:00
-- url     : https://prove2.me/theorems/d21794ff-1311-5ddd-b205-b65e04fd9477
-- title:
--   Gr Cech: mul T coe
-- statement:
--   The Gr Cech construction uses the mul T coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L27-L29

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
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}

theorem GlobalTheory.CompanionTheory.GrCech.mulT_coe (r : ℤ) {T : C} (u : Φ.A.obj T) (x : (gr Fil r).obj T) :
    (show sqM (Fil r) (Fil (r + 1)) T from mulT Fil r u x).1 =
      Ideal.Quotient.mk _ u * (show sqM (Fil r) (Fil (r + 1)) T from x).1 := by sorry
