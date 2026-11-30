-- Prove2me | Theorems.hex_6b.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_of_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:13.833258+00:00
-- url     : https://prove2.me/theorems/6b378eae-8033-58bd-a726-6b9438b0ee0a
-- title:
--   Loc Frame: g Idx of le
-- statement:
--   The Loc Frame construction uses the g Idx of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L20-L21

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {W : Type} [AddCommGroup W]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_of_le {A B : AddSubgroup W} (h : B ≤ A) : gIdx A B = Real.log ((B.relIndex A : ℕ) : ℝ) := by sorry
