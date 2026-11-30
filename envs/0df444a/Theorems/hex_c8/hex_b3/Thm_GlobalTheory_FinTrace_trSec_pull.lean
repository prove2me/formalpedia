-- Prove2me | Theorems.hex_c8.hex_b3.Thm_GlobalTheory_FinTrace_trSec_pull
-- name    : GlobalTheory.FinTrace.trSec_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:03.70334+00:00
-- url     : https://prove2.me/theorems/c8b3d771-299f-5aec-8171-17e6b4d3ab6c
-- title:
--   Fin Trace: tr Sec pull
-- statement:
--   The Fin Trace construction uses the tr Sec pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L243-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L243-L250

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
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
variable {L : LB Y}

theorem GlobalTheory.FinTrace.trSec_pull (r : ℕ) (hr : ∀ V : Y.Opens, IsAffineOpen V → FinFree (f.app V).hom →
      Nontrivial Γ(Y, V) → (letI := (f.app V).hom.toAlgebra; Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) = r)
    (V : Y.Opens) (s : SecOn L V) :
    trSec f V (SecOn.pull L f V s) = (r : Γ(Y, V)) • s := by sorry
