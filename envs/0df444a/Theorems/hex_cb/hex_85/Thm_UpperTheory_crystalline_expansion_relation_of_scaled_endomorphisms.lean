-- Prove2me | Theorems.hex_cb.hex_85.Thm_UpperTheory_crystalline_expansion_relation_of_scaled_endomorphisms
-- name    : UpperTheory.crystalline_expansion_relation_of_scaled_endomorphisms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:42:14.290869+00:00
-- url     : https://prove2.me/theorems/cb854f61-d238-5c6d-979b-fa6c0de65169
-- title:
--   Upper Theory: crystalline expansion relation of scaled endomorphisms
-- statement:
--   The Upper Theory construction uses the crystalline expansion relation of scaled endomorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/CrystallineExpansionRelationOfScaledEndomorphism.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/CrystallineExpansionRelationOfScaledEndomorphism.lean#L109-L122

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_81.hex_ec.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrystallineExpansionRelationOfScaledEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison

theorem UpperTheory.crystalline_expansion_relation_of_scaled_endomorphisms :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (B : PB l K) (M : Model l K) (j f n N r s κ : ℕ) (_ : κ ≠ 0)
        {ι : Type} [Fintype ι] (A : Fin (n + 1) → (M.V j →ₗ[ℚ_[l]] M.V j)) (v : ι → M.T j) (c : ι → Acris l)
        (w : Fin (n + 1) → ι → M.T j) (σ : Fin (n + 1) → ℤ)
        (_ : ∀ i k, M.toV j (w i k) = (l ^ s : ℕ) • A i (M.toV j (v k)))
        (_ : vec B M j 0 (fun q : Fin (n + 1) × ι => w q.1 q.2)
          (fun q => (κ : Acris l) * (((σ q.1 : ℤ) : Acris l) * (l : Acris l) ^ (f * (q.1 : ℕ) * r) * (phiA l)^[f * (n - q.1 + N)] (c q.2))) = 0),
        ∑ i : Fin (n + 1), σ i • TensorProduct.map (A i) (B.φ.toLinearMap ^ (f * (n - i + N))) (vec B M j r v c) = 0 := by sorry
