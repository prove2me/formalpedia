-- Prove2me | Theorems.hex_cb.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_right__968ecee047ea
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_right__968ecee047ea
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:57.331203+00:00
-- url     : https://prove2.me/theorems/cb0af00c-e500-4628-a096-3be93cff80d4
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul right  968ecee047ea: P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul right  968ecee047ea
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul right  968ecee047ea construction uses the P2 M Global Theory Companion Theory Ar Cusp Period Iso ip smul right  968ecee047ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L22-L23

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_right__968ecee047ea (R : RiemLat E g Λ) (c : ℂ) (x y : Fin g → ℂ) : R.ip x (c • y) = c * R.ip x y := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«PeriodIso».«ip_smul_right'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_right__968ecee047ea
