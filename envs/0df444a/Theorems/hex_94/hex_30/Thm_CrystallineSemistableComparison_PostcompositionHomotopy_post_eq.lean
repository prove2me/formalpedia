-- Prove2me | Theorems.hex_94.hex_30.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_eq
-- name    : CrystallineSemistableComparison.PostcompositionHomotopy.post_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:33.546334+00:00
-- url     : https://prove2.me/theorems/9430c7ab-c2cc-518c-bac8-fcaac6a78735
-- title:
--   Postcomposition Homotopy: post eq
-- statement:
--   The Postcomposition Homotopy construction uses the post eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L48-L54

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.PostcompositionHomotopy.post_eq (K : Cx R) {F G : Shv R} (φ : F ⟶ G)
    (g : (injectiveResolution F).cocomplex ⟶ (injectiveResolution G).cocomplex)
    (hg : (injectiveResolution F).ι ≫ g = (CochainComplex.single₀ _).map φ ≫ (injectiveResolution G).ι)
    (n : ℤ) (x : HK R K F n) :
    HK.post R K φ n x = cpost K (Cocycle.ofHom (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)) n n (add_zero n) x := by sorry
