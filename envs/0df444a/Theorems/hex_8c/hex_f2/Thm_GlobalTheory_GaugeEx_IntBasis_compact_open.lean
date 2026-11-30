-- Prove2me | Theorems.hex_8c.hex_f2.Thm_GlobalTheory_GaugeEx_IntBasis_compact_open
-- name    : GlobalTheory.GaugeEx.IntBasis.compact_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:46:30.995212+00:00
-- url     : https://prove2.me/theorems/8cf2368c-1abf-5cf0-b50e-2a526d76f529
-- title:
--   Int Basis: compact open
-- statement:
--   The Int Basis construction uses the compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralPointsFinitePlaceTensorProperties.lean#L76-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralPointsFinitePlaceTensorProperties.lean#L76-L93

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.IntBasis
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.GaugeEx.IntBasis.compact_open : IsCompact (intV b v) ∧ IsOpen (intV b v) := by sorry
