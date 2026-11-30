-- Prove2me | Theorems.hex_bf.hex_13.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_iso
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.eqv_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:45.850341+00:00
-- url     : https://prove2.me/theorems/bf1366db-ced2-538f-a6c2-a76e607d2048
-- title:
--   Cmp: eqv iso
-- statement:
--   The Cmp construction uses the eqv iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L23-L27

import Mathlib
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
import Definitions.hex_64.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureMaximalResidueOfAlgClosedStatement
import Definitions.hex_20.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidueStatement
import Definitions.hex_8d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAicLocalSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {R : Type} [CommRing R] (F : Shv R)

theorem GlobalTheory.GenusTwoPureComparison.Cmp.eqv_iso {E E' : Spc} (f : E ⟶ E') [IsIso f] : Eqv R f F := by sorry
