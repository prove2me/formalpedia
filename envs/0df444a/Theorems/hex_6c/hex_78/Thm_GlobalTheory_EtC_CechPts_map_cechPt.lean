-- Prove2me | Theorems.hex_6c.hex_78.Thm_GlobalTheory_EtC_CechPts_map_cechPt
-- name    : GlobalTheory.EtC.CechPts.map_cechPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T14:43:37.616938+00:00
-- url     : https://prove2.me/theorems/6c78d373-5f5b-573c-8349-f0ef46407a9e
-- title:
--   Cech Pts: map cech Pt
-- statement:
--   The Cech Pts construction uses the map cech Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeSheafHomValueAtCechNerveSimplexBijective.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeSheafHomValueAtCechNerveSimplexBijective.lean#L19-L23

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafHomEquivNaturalSections
import Definitions.hex_3f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CechPts
variable {Y X : Scheme.{0}} (f : Y ⟶ X) (k : ℕ) {Z : Scheme.{0}} (x : Z ⟶ X) (y : Fin (k + 1) → (Z ⟶ Y))
  (h : ∀ i, y i ≫ f = x)

theorem GlobalTheory.EtC.CechPts.map_cechPt {U : Scheme.{0}} (g : U ⟶ Z) :
    ((cech f).obj (op ⦋k⦌)).map g.op (cechPt f k x y h) = (cmp f k x y h).app (op U) g := by sorry
