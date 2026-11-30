-- Prove2me | Theorems.hex_ac.hex_07.Thm_GlobalTheory_FinTrace_finrank_app_of_finrank
-- name    : GlobalTheory.FinTrace.finrank_app_of_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:04:00.778551+00:00
-- url     : https://prove2.me/theorems/ac071084-5dd0-5c74-9b1d-8bddc7ffa81b
-- title:
--   Fin Trace: finrank app of finrank
-- statement:
--   The Fin Trace construction uses the finrank app of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L141-L150

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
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
open GlobalTheory.FiniteAmple GlobalTheory.LB
open GlobalTheory.FlatNorm (FreeOpen)
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem GlobalTheory.FinTrace.finrank_app_of_finrank (r : ℕ) (hr : ∀ y, f.finrank y = r) (V : Y.Opens) (hV : IsAffineOpen V)
    (hF : FinFree (f.app V).hom) (hN : Nontrivial Γ(Y, V)) :
    (letI := (f.app V).hom.toAlgebra; Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) = r := by sorry
