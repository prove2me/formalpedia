-- Prove2me | Theorems.hex_be.hex_7c.Thm_UpperTheory_crisFrobenius_iterate_evalEtaleFamily
-- name    : UpperTheory.crisFrobenius_iterate_evalEtaleFamily
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:42:12.368669+00:00
-- url     : https://prove2.me/theorems/be7cc5b5-d604-513e-b315-7db5467efa0e
-- title:
--   Upper Theory: cris Frobenius iterate eval Etale Family
-- statement:
--   The Upper Theory construction uses the cris Frobenius iterate eval Etale Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/CrisFrobeniusIterateEvalEtaleFamily.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/CrisFrobeniusIterateEvalEtaleFamily.lean#L20-L26

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_3c.hex_ac.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrisFrobeniusIterateEvalEtaleFamily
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

theorem UpperTheory.crisFrobenius_iterate_evalEtaleFamily :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (e : E.EtFam l K), e.Phi → ∀ (M : Model l K) (j n N : ℕ) {ι : Type} [Fintype ι] (v : ι → M.T j) (c : ι → Acris l),
        (phiH M.P n j)^[N] (evE e M j n v c) = evE e M j n v (fun k => (phiA l)^[N] (c k)) := by sorry
