-- Prove2me | Theorems.hex_99.hex_c5.Thm_UpperTheory_galoisAction_evalEtaleFamily_exists_denominator
-- name    : UpperTheory.galoisAction_evalEtaleFamily_exists_denominator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T01:14:20.263008+00:00
-- url     : https://prove2.me/theorems/99c5182a-1ca5-526a-85c2-b7d77ff75df7
-- title:
--   Upper Theory: galois Action eval Etale Family exists denominator
-- statement:
--   The Upper Theory construction uses the galois Action eval Etale Family exists denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/GaloisActionEvalEtaleFamilyExistsDenominator.lean#L67-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/GaloisActionEvalEtaleFamilyExistsDenominator.lean#L67-L85

import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
import Definitions.hex_6b.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisActionEvalEtaleFamilyExistsDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers UpperTheory.Ru.crystallineComparison
set_option maxHeartbeats 1000000

theorem UpperTheory.galoisAction_evalEtaleFamily_exists_denominator :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (B₀ : PB l K) (e : E.EtFam l K), e.Good → ∀ (M : Model l K) (j r : ℕ) {ι : Type} [Fintype ι] (v : ι → M.T j) (c : ι → Acris l)
        (g : K.fixingSubgroup) (χ : ℤ_[l]ˣ), galA g (tA l) = zA l χ * tA l → IsInv B₀ M j (vec B₀ M j r v c) →
        ∃ a b : ℕ, ∀ n, ((l : Acris l) ^ a * tA l ^ b) • M.galMH (IntermediateField.fixingSubgroupEquiv K g) n j (evE e M j n v c) =
          ((l : Acris l) ^ a * tA l ^ b * zA l χ ^ r) • evE e M j n v c := by sorry
