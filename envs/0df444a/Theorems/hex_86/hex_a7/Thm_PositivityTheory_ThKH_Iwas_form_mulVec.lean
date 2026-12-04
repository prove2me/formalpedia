-- Prove2me | Theorems.hex_86.hex_a7.Thm_PositivityTheory_ThKH_Iwas_form_mulVec
-- name    : PositivityTheory.ThKH.Iwas.form_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:37.401252+00:00
-- url     : https://prove2.me/theorems/86a7e1c7-1ddb-5c31-b12d-58c05d4c85b3
-- title:
--   Iwas: form mul Vec
-- statement:
--   The Iwas construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L66-L70

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_UnitarySwap_form_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
omit [NumberField F] [NumberField E]

theorem PositivityTheory.ThKH.Iwas.form_mulVec (J P : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    form σ J (P *ᵥ x) (P *ᵥ y) = x ⬝ᵥ (Pᵀ * J * P.map σ) *ᵥ fun i => σ (y i) := by sorry
