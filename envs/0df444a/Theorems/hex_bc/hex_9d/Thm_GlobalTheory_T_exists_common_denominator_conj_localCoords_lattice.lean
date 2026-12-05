-- Prove2me | Theorems.hex_bc.hex_9d.Thm_GlobalTheory_T_exists_common_denominator_conj_localCoords_lattice
-- name    : GlobalTheory.T.exists_common_denominator_conj_localCoords_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:30:58.944065+00:00
-- url     : https://prove2.me/theorems/bc9d70b3-6854-5261-9009-3219be78387e
-- title:
--   T: exists common denominator conj local Coords lattice
-- statement:
--   The T construction uses the exists common denominator conj local Coords lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonDenominatorConjLocalCoordsLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonDenominatorConjLocalCoordsLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLattice
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_common_denominator_conj_localCoords_lattice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (w : HeightOneSpectrum (𝓞 E)), (∀ x, w.valuation E (σ x) = w.valuation E x) → (∀ a : E, w.valuation E a ≤ 1 → ∃ s : 𝓞 E, s ∉ w.asIdeal ∧ ∃ r : 𝓞 E, (s : E) * a = r) → ∀ (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), L.FG → ∀ (X : Matrix (Fin n) (Fin n) E), (∀ x ∈ L, ∀ i, w.valuation E ((X⁻¹ *ᵥ x) i) ≤ 1) → ∃ s : 𝓞 E, s ∉ w.asIdeal ∧ ∀ x ∈ L, ∀ i, ∃ r : 𝓞 E, (s : E) * σ ((X⁻¹ *ᵥ x) i) = r := by sorry
