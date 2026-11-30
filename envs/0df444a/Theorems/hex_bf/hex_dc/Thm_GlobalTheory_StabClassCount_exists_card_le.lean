-- Prove2me | Theorems.hex_bf.hex_dc.Thm_GlobalTheory_StabClassCount_exists_card_le
-- name    : GlobalTheory.StabClassCount.exists_card_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:12.741141+00:00
-- url     : https://prove2.me/theorems/bfdc541d-12cf-5ee6-bc5a-ec8b04ab9d3e
-- title:
--   Stab Class Count: exists card le
-- statement:
--   The Stab Class Count construction uses the exists card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L84-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L84-L115

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount

theorem GlobalTheory.StabClassCount.exists_card_le (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] :
    ∃ c : ℕ, ∀ m : ℕ, 0 < m → ∃ T : Finset (GAd σ J), T.card ≤ m ^ c ∧ ∀ g : GAd σ J,
      (∀ v, ∀ y ∈ latLoc F L v, m • ((matHom (Fv F v) σ J (proj σ J v g)).1 *ᵥ y) ∈ latLoc F L v ∧
        m • ((matHom (Fv F v) σ J (proj σ J v g)⁻¹).1 *ᵥ y) ∈ latLoc F L v) →
      ∃ x ∈ T, ∀ v, (proj σ J v x)⁻¹ * proj σ J v g ∈ stabLoc σ J L v := by sorry
