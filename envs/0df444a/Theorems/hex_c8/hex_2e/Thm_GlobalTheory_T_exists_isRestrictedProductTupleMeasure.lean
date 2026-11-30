-- Prove2me | Theorems.hex_c8.hex_2e.Thm_GlobalTheory_T_exists_isRestrictedProductTupleMeasure
-- name    : GlobalTheory.T.exists_isRestrictedProductTupleMeasure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:29:57.983137+00:00
-- url     : https://prove2.me/theorems/c82e3e99-32e8-5105-816d-58d01b63e99d
-- title:
--   T: exists is Restricted Product Tuple Measure
-- statement:
--   The T construction uses the exists is Restricted Product Tuple Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRestrictedProductTupleMeasureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRestrictedProductTupleMeasureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRestrictedProductTupleMeasure
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_4c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRestrictedProductTupleMeasureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isRestrictedProductTupleMeasure : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (n M : ℕ) (mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)), Conv b mi mv → ∃ ν, IsProd b ν mi mv := by sorry
