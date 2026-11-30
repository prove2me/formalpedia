-- Prove2me | Theorems.hex_93.hex_60.Thm_GlobalTheory_ArcLie_isDerivAt0_lift
-- name    : GlobalTheory.ArcLie.isDerivAt0_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:33.983136+00:00
-- url     : https://prove2.me/theorems/9360e3db-4667-5591-933f-39eddbfb5ac7
-- title:
--   Arc Lie: is Deriv At0 lift
-- statement:
--   The Arc Lie construction uses the is Deriv At0 lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L235-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L235-L245

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} {f : X' ⟶ X} {φ : G'.left ⟶ G.left}

theorem GlobalTheory.ArcLie.isDerivAt0_lift (h : IsPullback φ G'.hom G.hom f) {g : ℕ} (x' : Sp ℂ ⟶ X')
    (e : (Fin g → ℂ) → (Sp ℂ ⟶ G'.left)) (he : ∀ z, e z ≫ G'.hom = x') (hol : IsHolTo Set.univ (fun z => e z ≫ φ))
    {w : Fin g → ℂ} (v : Sp (DualNumber ℂ) ⟶ G'.left) (hv : v ≫ G'.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x')
    (hd : IsDerivAt0 (fun z => e z ≫ φ) w (v ≫ φ)) : IsDerivAt0 e w v := by sorry
