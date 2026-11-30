-- Prove2me | Theorems.hex_c6.hex_e9.Thm_GlobalTheory_GaugeEx_fibAt_similitude
-- name    : GlobalTheory.GaugeEx.fibAt_similitude
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:32.782147+00:00
-- url     : https://prove2.me/theorems/c6e9cfbf-e45d-50cb-9a5b-9438434055eb
-- title:
--   Gauge Ex: fib At similitude
-- statement:
--   The Gauge Ex construction uses the fib At similitude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreMeasuresTransportUnitarySimilitude.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreMeasuresTransportUnitarySimilitude.lean#L74-L87

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_8b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnitsStatement
import Definitions.hex_34.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitude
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
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.fibAt_similitude : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R], Nice R → ∀ (M : ℕ) (J J₂ : Matrix (Fin M) (Fin M) E) (lam : Measure (R ⊗[F] E)) (ν : Measure R) (β c : R) (m : Measure (Fin 1 → Fin M → R ⊗[F] E)) (g : Matrix (Fin M) (Fin M) (R ⊗[F] E)), lam.IsAddHaarMeasure → ν.IsAddHaarMeasure → IsUnit g.det → IsUnit c → (∀ z, qR R σ J₂ (g.mulVec z) = c * qR R σ J z) → FibAt R σ J (tupMeas lam 1 M) ν β m → FibAt R σ J₂ (tupMeas lam 1 M) ν (c * β) ((modu (R ⊗[F] E) g.det * (modu R c)⁻¹) • m.map (lrAct g 1)) := by sorry
