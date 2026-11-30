-- Prove2me | Theorems.hex_cc.hex_63.Thm_GlobalTheory_GaugeEx_mem_latV_iff
-- name    : GlobalTheory.GaugeEx.mem_latV_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:12:17.371511+00:00
-- url     : https://prove2.me/theorems/cc634857-7f82-59e5-8493-8c2a187f0fe2
-- title:
--   Gauge Ex: mem lat V iff
-- statement:
--   The Gauge Ex construction uses the mem lat V iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/T2SpaceNumberFieldInfiniteAdeles.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/T2SpaceNumberFieldInfiniteAdeles.lean#L181-L182

import Mathlib
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_58.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrt
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem GlobalTheory.GaugeEx.mem_latV_iff (v : HeightOneSpectrum (𝓞 F)) {M n : ℕ} (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    Y ∈ latV b v ↔ ∀ a i, Y a i ∈ intV b v := by sorry
