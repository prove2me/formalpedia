-- Prove2me | Theorems.hex_b2.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Lat_wedge_matrix_mul_family
-- name    : GlobalTheory.CompanionTheory.Ar.Lat.wedge_matrix_mul_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:05:38.656074+00:00
-- url     : https://prove2.me/theorems/b2c3fc79-163b-42dc-904e-358f6c175e69
-- title:
--   Lat: wedge matrix mul family
-- statement:
--   The Lat construction uses the wedge matrix mul family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiChangeOfBasisDet.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiChangeOfBasisDet.lean#L5-L29

import Mathlib
import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lat

theorem GlobalTheory.CompanionTheory.Ar.Lat.wedge_matrix_mul_family (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ)
    (e : Fin n → V) (P : Matrix (Fin n) (Fin n) Ω) :
    exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) = P.det • exteriorPower.ιMulti Ω n e := by sorry
