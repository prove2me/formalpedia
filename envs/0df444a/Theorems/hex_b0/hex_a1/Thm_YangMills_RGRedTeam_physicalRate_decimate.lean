-- Prove2me | Theorems.hex_b0.hex_a1.Thm_YangMills_RGRedTeam_physicalRate_decimate
-- name    : YangMills.RGRedTeam.physicalRate_decimate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:18:32.425527+00:00
-- url     : https://prove2.me/theorems/b0a15ffb-81c2-5325-a023-098f81040e94
-- title:
--   Temporal decimation preserves the physical logarithmic rate
-- statement:
--   For every $l\ne0$ and real step $s$, replacing $l$ by $l^2$ and $s$ by $2s$ leaves $-\log(l)/s$ unchanged. This is exact algebraic rate transport for the two-state decimation model.
-- source:
--   Direct development, results/yang-mills-spectral/OneBlock.lean, declaration YangMills.RGRedTeam.physicalRate_decimate, lines 114-120; exact extracted statement/proof spans, scoped source audit, and Lean type-equality verification.

import Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.RGRedTeam

theorem YangMills.RGRedTeam.physicalRate_decimate {l : ℝ} (hl : l ≠ 0) (s : ℝ) :
    physicalRate (l * l) (2 * s) = physicalRate l s := by sorry
