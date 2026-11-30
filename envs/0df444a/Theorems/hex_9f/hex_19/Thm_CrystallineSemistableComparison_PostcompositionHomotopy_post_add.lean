-- Prove2me | Theorems.hex_9f.hex_19.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_add
-- name    : CrystallineSemistableComparison.PostcompositionHomotopy.post_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:35.946058+00:00
-- url     : https://prove2.me/theorems/9f190879-117a-5284-bc00-ea898fcf33b1
-- title:
--   Postcomposition Homotopy: post add
-- statement:
--   The Postcomposition Homotopy construction uses the post add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L60-L67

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

theorem CrystallineSemistableComparison.PostcompositionHomotopy.post_add (K : Cx R) {F G : Shv R} (φ ψ : F ⟶ G) (n : ℤ) (x : HK R K F n) :
    HK.post R K (φ + ψ) n x = HK.post R K φ n x + HK.post R K ψ n x := by sorry
