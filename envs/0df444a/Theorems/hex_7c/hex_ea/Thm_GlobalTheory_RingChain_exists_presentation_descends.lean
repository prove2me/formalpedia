-- Prove2me | Theorems.hex_7c.hex_ea.Thm_GlobalTheory_RingChain_exists_presentation_descends
-- name    : GlobalTheory.RingChain.exists_presentation_descends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:40:35.299426+00:00
-- url     : https://prove2.me/theorems/7cea8a61-5ee2-52cf-ab4e-b97ea820290d
-- title:
--   Ring Chain: exists presentation descends
-- statement:
--   The Ring Chain construction uses the exists presentation descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPresentationDescends.lean#L48-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPresentationDescends.lean#L48-L134

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationDescends
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.exists_presentation_descends (B : Type) [CommRing B] [IsDomain B] (h : ℕ) (ϖ : B) (P Q : Submodule B (Fin h → B))
    [Module.Finite B P] [Module.Projective B P] [Module.Finite B Q] [Module.Projective B Q] (h0 : ϖ ≠ 0)
    (hQ : baseOf ϖ h ≤ Q) (hQP : Q ≤ P) :
    ∃ (m₁ r₁ : ℕ) (u : Fin m₁ → P) (R₁ : Matrix (Fin m₁) (Fin r₁) B)
      (e : ((Fin m₁ → B) ⧸ LinearMap.range (Matrix.mulVecLin R₁)) ≃ₗ[B] Qt P Q) (T : Set B),
      (∀ x, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (∑ i, x i • u i)) ∧ T.Finite ∧
      ∀ (A' : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] (g : A' →+* B), Function.Injective g →
        g.IsIntegral → T ⊆ Set.range g → ∀ P' Q' : Submodule A' (Fin h → A'), (∀ x, x ∈ P' ↔ piMap g (Fin h) x ∈ P) →
        (∀ x, x ∈ Q' ↔ piMap g (Fin h) x ∈ Q) →
        ∃ (u' : Fin m₁ → P') (R₁' : Matrix (Fin m₁) (Fin r₁) A')
          (e' : ((Fin m₁ → A') ⧸ LinearMap.range (Matrix.mulVecLin R₁')) ≃ₗ[A'] Qt P' Q'),
          (∀ i, piMap g (Fin h) (u' i).1 = (u i).1) ∧ R₁'.map g = R₁ ∧
          ∀ x, e' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (∑ i, x i • u' i) := by sorry
