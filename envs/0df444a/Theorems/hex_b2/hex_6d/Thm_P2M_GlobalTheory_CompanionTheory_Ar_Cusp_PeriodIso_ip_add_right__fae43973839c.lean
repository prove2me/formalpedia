-- Prove2me | Theorems.hex_b2.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_right__fae43973839c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_right__fae43973839c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:38.898544+00:00
-- url     : https://prove2.me/theorems/b26d88f7-ead7-56b6-bd20-e48315cdce4d
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add right  fae43973839c: P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add right  fae43973839c
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add right  fae43973839c construction uses the P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add right  fae43973839c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L15-L16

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_right__fae43973839c (R : RiemLat E g Λ) (x y y' : Fin g → ℂ) : R.ip x (y + y') = R.ip x y + R.ip x y' := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«PeriodIso».«ip_add_right'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_right__fae43973839c
