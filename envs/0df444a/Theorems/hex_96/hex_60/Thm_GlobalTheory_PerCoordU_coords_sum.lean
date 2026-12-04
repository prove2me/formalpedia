-- Prove2me | Theorems.hex_96.hex_60.Thm_GlobalTheory_PerCoordU_coords_sum
-- name    : GlobalTheory.PerCoordU.coords_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:28.819329+00:00
-- url     : https://prove2.me/theorems/96603644-02d7-568d-bccc-009d10c0d088
-- title:
--   Per Coord U: coords sum
-- statement:
--   The Per Coord U construction uses the coords sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerCoordExists.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerCoordExists.lean#L19-L25

import Mathlib
import Definitions.hex_49.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapOneInjective
import Definitions.hex_ef.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRelationConverseConjAffineStatement
import Definitions.hex_65.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPosDefHermFormNearZeroMatrixStatement
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPeriodMapCompInjectiveRealLinearStatement
import Definitions.hex_62.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerCoordExists
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_PeriodCoord_det_ne_zero_of_pos
import Theorems.hex_9e.hex_11.Thm_GlobalTheory_PeriodCoord_exists_finset_of_mem_nhds
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_PeriodCoord_realMap_apply
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_PeriodCoord_realMap_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory.PELU
open GlobalTheory.PeriodCoord (realMap realMap_apply realMap_inj det_ne_zero_of_pos colMat exists_finset_of_mem_nhds)
open GlobalTheory GlobalTheory.PerCoordU
noncomputable section
variable {g : ℕ}

theorem GlobalTheory.PerCoordU.coords_sum {d : ℕ} (π : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] (Fin d → ℂ)) (S : Matrix (Fin g) (Fin g) ℂ) (k : Fin d) :
    π S k = ∑ i, ∑ j, S i j * π (Matrix.single i j 1) k := by sorry
