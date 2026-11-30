-- Prove2me | Theorems.hex_9c.hex_14.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_cpost_comp
-- name    : CrystallineSemistableComparison.PostcompositionHomotopy.cpost_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:26.161018+00:00
-- url     : https://prove2.me/theorems/9c14fbee-8b9d-5603-8c5a-c124334b8008
-- title:
--   Postcomposition Homotopy: cpost comp
-- statement:
--   The Postcomposition Homotopy construction uses the cpost comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L41-L46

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

theorem CrystallineSemistableComparison.PostcompositionHomotopy.cpost_comp (K : Cx R) {I J L : Cx R} (f : I ⟶ J) (g : J ⟶ L) (n : ℤ) (x : CohomologyClass K I n) :
    cpost K (Cocycle.ofHom (f ≫ g)) n n (add_zero n) x =
      cpost K (Cocycle.ofHom g) n n (add_zero n) (cpost K (Cocycle.ofHom f) n n (add_zero n) x) := by sorry
