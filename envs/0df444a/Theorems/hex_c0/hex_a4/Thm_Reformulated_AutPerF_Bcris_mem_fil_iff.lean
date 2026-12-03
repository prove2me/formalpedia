-- Prove2me | Theorems.hex_c0.hex_a4.Thm_Reformulated_AutPerF_Bcris_mem_fil_iff
-- name    : Reformulated.AutPerF.Bcris.mem_fil_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:21:34.643182+00:00
-- url     : https://prove2.me/theorems/c0a4b773-9d01-51b0-ba48-5f943a7ac3c9
-- title:
--   Bcris: mem fil iff
-- statement:
--   The Bcris construction uses the mem fil iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Comparison.lean#L362-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Comparison.lean#L362-L363

import Mathlib
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_a4.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamLog
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Theorems.hex_dc.hex_2b.Thm_Reformulated_AutPerF_BdR_mem_fil_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [IsDomain S] [ValuationRing S] [CharZero S] [IsAlgClosed (FractionRing S)]
open Reformulated.AutPerF.Bcris

theorem Reformulated.AutPerF.Bcris.mem_fil_iff (i : ℤ) (x : Bcris p R) : x ∈ fil p R i ↔ toBdR p R x ∈ BdR.fil p R i := by sorry
