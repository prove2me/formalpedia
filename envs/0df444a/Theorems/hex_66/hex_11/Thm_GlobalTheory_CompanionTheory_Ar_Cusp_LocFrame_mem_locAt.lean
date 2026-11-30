-- Prove2me | Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_locAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:33.660395+00:00
-- url     : https://prove2.me/theorems/6611ce1b-495e-55a0-97e9-c15a00120637
-- title:
--   Loc Frame: mem loc At
-- statement:
--   The Loc Frame construction uses the mem loc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L104-L105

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
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_locAt {W : Type} [AddCommGroup W] [Module (𝓞 L) W] {v : FinitePlace L} {A : Submodule (𝓞 L) W}
    {x : W} : x ∈ locAt v A ↔ ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧ t • x ∈ A := by sorry
