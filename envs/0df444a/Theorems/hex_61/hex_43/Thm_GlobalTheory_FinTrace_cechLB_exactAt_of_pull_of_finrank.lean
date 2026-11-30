-- Prove2me | Theorems.hex_61.hex_43.Thm_GlobalTheory_FinTrace_cechLB_exactAt_of_pull_of_finrank
-- name    : GlobalTheory.FinTrace.cechLB_exactAt_of_pull_of_finrank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:54.12952+00:00
-- url     : https://prove2.me/theorems/61438e8c-f30e-5111-b58a-cb6bedd21307
-- title:
--   Fin Trace: cech LB exact At of pull of finrank
-- statement:
--   The Fin Trace construction uses the cech LB exact At of pull of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L406-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L406-L409

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem GlobalTheory.FinTrace.cechLB_exactAt_of_pull_of_finrank (r : ℕ) (hr : ∀ y, f.finrank y = r)
    (hu : IsUnit (r : Γ(Y, ⊤))) (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) (n : ℕ)
    (h : (cechLB (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i)).ExactAt n) : (cechLB q L D).ExactAt n := by sorry
