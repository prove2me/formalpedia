-- Prove2me | Theorems.hex_65.hex_a2.Thm_GlobalTheory_ZJ_sub_const_mem_span
-- name    : GlobalTheory.ZJ.sub_const_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:35:36.942219+00:00
-- url     : https://prove2.me/theorems/65a24626-54ee-59fe-8646-5d9b8f265bba
-- title:
--   ZJ: sub const mem span
-- statement:
--   The ZJ construction uses the sub const mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L15-L55

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.sub_const_mem_span {S L k : Type} [CommRing S] [IsLocalRing S] [CommRing L] [_root_.IsReduced L]
    [Field k] (hk : ∀ x : k, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (κ : k →+* L) (ε : L →+* k) (hεκ : ∀ x, ε (κ x) = x) (hu : ∀ x, ε x ≠ 0 → IsUnit x)
    (ψ : S →+* L) {g : ℕ} (v : Fin g → S) (J : Ideal S) (hJ : ∀ x ∈ J, ψ x = 0)
    (hm : IsLocalRing.maximalIdeal S = Ideal.span (Set.range v) ⊔ J.radical) (a : S) :
    ψ a - κ (ε (ψ a)) ∈ Ideal.span (Set.range fun i => ψ (v i)) := by sorry
