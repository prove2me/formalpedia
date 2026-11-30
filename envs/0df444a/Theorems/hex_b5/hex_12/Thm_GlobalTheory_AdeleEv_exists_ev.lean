-- Prove2me | Theorems.hex_b5.hex_12.Thm_GlobalTheory_AdeleEv_exists_ev
-- name    : GlobalTheory.AdeleEv.exists_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:32:14.291458+00:00
-- url     : https://prove2.me/theorems/b5124794-9fd7-41f9-b579-b667204f8e87
-- title:
--   Adele Ev: exists ev
-- statement:
--   The Adele Ev construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsLevFnPow.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsLevFnPow.lean#L69-L97

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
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
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
open GlobalTheory GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AdeleEv.exists_ev (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (τ : E →+* PadicAlgCl l)
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (hK : ∀ x, τ x ∈ K) :
    ∃ ev : E ⊗[F] FiniteAdeleRing (𝓞 F) F →+* PadicAlgCl l, (∀ x, ev (x ⊗ₜ[F] 1) = τ x) ∧ (∀ z, ev z ∈ K) ∧
      ∀ z ∈ Formalism.L2.Herm.intAf F E, ‖ev z‖ ≤ 1 := by sorry
