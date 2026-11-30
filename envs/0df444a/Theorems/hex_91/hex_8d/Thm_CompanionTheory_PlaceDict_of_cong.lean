-- Prove2me | Theorems.hex_91.hex_8d.Thm_CompanionTheory_PlaceDict_of_cong
-- name    : CompanionTheory.PlaceDict.of_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:13.317269+00:00
-- url     : https://prove2.me/theorems/918debd2-20fd-4fed-8ac9-e39ce0c92c83
-- title:
--   Place Dict: of cong
-- statement:
--   The Place Dict construction uses the of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L84-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L84-L109

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem CompanionTheory.PlaceDict.of_cong [Algebra.IsAlgebraic E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω) {q : ℕ} (hq : q ≠ 0)
    (hg : ∀ b : 𝓞 Ω, g • b - b ^ q ∈ cen A) :
    g ∈ A.decompositionSubgroup E ∧ ∀ x ∈ A, g x - x ^ q ∈ A.nonunits := by sorry
