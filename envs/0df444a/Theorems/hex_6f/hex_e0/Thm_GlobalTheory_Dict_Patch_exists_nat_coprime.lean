-- Prove2me | Theorems.hex_6f.hex_e0.Thm_GlobalTheory_Dict_Patch_exists_nat_coprime
-- name    : GlobalTheory.Dict.Patch.exists_nat_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:52:54.014124+00:00
-- url     : https://prove2.me/theorems/6fe0ffab-da3a-51d8-a922-dc9dc4f60cc0
-- title:
--   Patch: exists nat coprime
-- statement:
--   The Patch construction uses the exists nat coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L18-L46

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Patch
open GlobalTheory.SW.Base
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Dict.Patch.exists_nat_coprime (𝔞 : Ideal (𝓞 E)) (M : ℕ) (h0 : 𝔞 ≠ ⊥)
    (h : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)})) : ∃ a : ℕ, 0 < a ∧ a.Coprime M ∧ (a : 𝓞 E) ∈ 𝔞 := by sorry
