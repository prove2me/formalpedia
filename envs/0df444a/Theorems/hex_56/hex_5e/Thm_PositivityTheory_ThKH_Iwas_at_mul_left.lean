-- Prove2me | Theorems.hex_56.hex_5e.Thm_PositivityTheory_ThKH_Iwas_at_mul_left
-- name    : PositivityTheory.ThKH.Iwas.at_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:55.732486+00:00
-- url     : https://prove2.me/theorems/565e9366-aaaa-5338-ac95-433cfbb7bdd5
-- title:
--   Iwas: at mul left
-- statement:
--   The Iwas construction uses the at mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasAd.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasAd.lean#L124-L125

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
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
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
omit [NumberField E]

theorem PositivityTheory.ThKH.Iwas.at_mul_left [Fintype κ] {M : Matrix ι κ (AE F E)} (hM : At (evFin F v) M) (N : Matrix κ μ (AE F E)) :
    At (evFin F v) (M * N) := by sorry
