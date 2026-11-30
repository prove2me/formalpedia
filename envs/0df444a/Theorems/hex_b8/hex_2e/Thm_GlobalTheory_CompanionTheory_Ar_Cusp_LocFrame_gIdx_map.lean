-- Prove2me | Theorems.hex_b8.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_map
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:12.267039+00:00
-- url     : https://prove2.me/theorems/b82e8cfa-a328-5f40-98fc-df27dd78d36d
-- title:
--   Loc Frame: g Idx map
-- statement:
--   The Loc Frame construction uses the g Idx map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L66-L68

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_map {W' : Type} [AddCommGroup W'] (f : W →+ W') (hf : Function.Injective f)
    (A B : AddSubgroup W) : gIdx (A.map f) (B.map f) = gIdx A B := by sorry
