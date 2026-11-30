-- Prove2me | Theorems.hex_a6.hex_86.Thm_GlobalTheory_SatakeBound_esymm_map_mul
-- name    : GlobalTheory.SatakeBound.esymm_map_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:40.543308+00:00
-- url     : https://prove2.me/theorems/a6867f58-9e08-5f50-b1e0-f3824b434ceb
-- title:
--   Satake Bound: esymm map mul
-- statement:
--   The Satake Bound construction uses the esymm map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SatakeParametersBoundedLatticeEigenfunction.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SatakeParametersBoundedLatticeEigenfunction.lean#L13-L23

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_11.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLeStatement
import Definitions.hex_f8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentityStatement
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfRecurrenceGrowthStatement
import Definitions.hex_66.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeParametersBoundedLatticeEigenfunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeBound
open GlobalTheory.LatHecke

theorem GlobalTheory.SatakeBound.esymm_map_mul (c : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (s.map (fun x => c * x)).esymm k = c ^ k * s.esymm k := by sorry
