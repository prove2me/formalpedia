-- Prove2me | Theorems.hex_51.hex_ea.Thm_CrystallineSemistableComparison_CyclicComplexMaps_cpost_of_aug
-- name    : CrystallineSemistableComparison.CyclicComplexMaps.cpost_of_aug
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:47.656302+00:00
-- url     : https://prove2.me/theorems/51ea8656-fd6b-5551-b3e1-c9abf997aec3
-- title:
--   Cyclic Complex Maps: cpost of aug
-- statement:
--   The Cyclic Complex Maps construction uses the cpost of aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L93-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L93-L143

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
variable {Q : ℕ} [NeZero Q]

theorem CrystallineSemistableComparison.CyclicComplexMaps.cpost_of_aug {R : Type} [CommRing R] (K : Cx R) {F G : Shv R} (φ : F ⟶ G)
    (g : (injectiveResolution F).cochainComplex ⟶ (injectiveResolution G).cochainComplex)
    (hg : resι R F ≫ g.f 0 = φ ≫ resι R G) (n : ℤ) (x : HK R K F n) :
    cpost K (Cocycle.ofHom g) n n (add_zero n) x = HK.post R K φ n x := by sorry
