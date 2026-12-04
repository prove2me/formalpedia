-- Prove2me | Theorems.hex_b6.hex_68.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_yc_term
-- name    : GlobalTheory.CechPoset.CechPosetH2Surjective.yc_term
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:44:34.988918+00:00
-- url     : https://prove2.me/theorems/b6684c05-0fff-5f18-bb5e-1d9783184576
-- title:
--   Cech Poset H2 Surjective: yc term
-- statement:
--   The Cech Poset H2 Surjective construction uses the yc term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosetTwoCocycleEqCechImageAddCoboundary.lean#L149-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosetTwoCocycleEqCechImageAddCoboundary.lean#L149-L160

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechPoset
open GlobalTheory.CechPoset.CechPosetH2Surjective
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] {F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CechPoset.CechPosetH2Surjective.yc_term (w : Z2 F) (t : {s : Finset κ // s.card = 2 + 1 + 1}) (x : t.1) {i j k : κ}
    (e : t.1.erase x.1 = {i, j, k}) (hij : i < j) (hjk : j < k) :
    mp F (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx t x))) (b := ne _ (card_nonempty t))
      (Finset.erase_subset x.1 t.1)) (yc w.1 (GlobalTheory.Cube.eraseIdx t x)) =
      -V w.1 k j i (ne t.1 (card_nonempty t)) := by sorry
