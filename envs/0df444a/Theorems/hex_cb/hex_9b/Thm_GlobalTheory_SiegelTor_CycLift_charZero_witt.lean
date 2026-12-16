-- Prove2me | Theorems.hex_cb.hex_9b.Thm_GlobalTheory_SiegelTor_CycLift_charZero_witt
-- name    : GlobalTheory.SiegelTor.CycLift.charZero_witt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:36.255492+00:00
-- url     : https://prove2.me/theorems/cb9beffc-801b-5eb9-acfa-b6adaf246a28
-- title:
--   Cyc Lift: char Zero witt
-- statement:
--   The Cyc Lift construction uses the char Zero witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteLocalDomainLiftCyclotomicAway.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteLocalDomainLiftCyclotomicAway.lean#L12-L25

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteLocalDomainLiftCyclotomicAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTor GlobalTheory.SiegelTor.CycLift

theorem GlobalTheory.SiegelTor.CycLift.charZero_witt (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by sorry
