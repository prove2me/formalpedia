-- Prove2me | Theorems.hex_ad.hex_6e.Thm_UpperTheory_hecke_correspondence_product
-- name    : UpperTheory.hecke_correspondence_product
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:09.739642+00:00
-- url     : https://prove2.me/theorems/ad6ee8dd-3c8f-5528-bd65-5a3de5467cf9
-- title:
--   Upper Theory: hecke correspondence product
-- statement:
--   The Upper Theory construction uses the hecke correspondence product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/HeckeCorrespondenceProduct.lean#L69-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/HeckeCorrespondenceProduct.lean#L69-L106

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsKill
import Definitions.hex_f0.hex_f5.Def_Development_AutomorphicArithmetic_EtaleIdempotents_HeckeCorrespondenceProduct
import Theorems.hex_e5.hex_df.Thm_P2M_UpperTheory_Reformulated_B_Qk55_exists_kill__11a6c37f06f5
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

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

theorem UpperTheory.hecke_correspondence_product :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (M W : Model l K) (π : W.X ⟶ M.X) (hπ : π ≫ M.p = W.p) (j n : ℕ)
        (T : Fin (n + 1) → Corr l M.X) (hr : ∀ i, (T i).r ≫ M.p = (T i).p ≫ M.p)
        (A : Fin (n + 1) → (M.V j →ₗ[ℚ_[l]] M.V j)) (_ : ∀ i, IsHk M (T i) (hr i) j (A i))
        (z : ∀ i, Fin (T i).d → (W.X ⟶ (T i).Z)) (hz : ∀ i a, z i a ≫ (T i).p = π)
        (_ : ∀ i (X : Scheme.{0}) (y : X ⟶ W.X), IsUnit (l : Γ(X, ⊤)) → SplitOn (T i).p (y ≫ π) fun a => y ≫ z i a)
        {ι : Type} [Fintype ι] (v : ι → M.T j),
        ∃ (s b : ℕ) (w : Fin (n + 1) → ι → M.T j), (∀ i k, M.toV j (w i k) = (l ^ s : ℕ) • A i (M.toV j (v k))) ∧
          ∀ i k, (l ^ b : ℕ) • Model.pullT π hπ j (w i k) = (l ^ (s + b) : ℕ) •
            ∑ a, Model.pullT (z i a ≫ (T i).r) (by rw [Category.assoc, hr, ← Category.assoc, hz, hπ]) j (v k) := by sorry
