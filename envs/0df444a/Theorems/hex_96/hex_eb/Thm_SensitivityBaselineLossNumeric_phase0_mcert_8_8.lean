-- Prove2me | Theorems.hex_96.hex_eb.Thm_SensitivityBaselineLossNumeric_phase0_mcert_8_8
-- name    : SensitivityBaselineLossNumeric.phase0_mcert_8_8
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T15:48:43.345302+00:00
-- url     : https://prove2.me/theorems/96eb42e3-bfe7-4f42-8416-03cc831ec047
-- title:
--   Unary baseline loss certificate at ranks $(8,8)$
-- statement:
--   Fix ranks $(i,j)=(8,8)$ in the twelve-rank unary Paley recipe $r_0$. Let $v$ be the checkpoint input profile, $w$ its first recorded image, and $D_{i,j}$ the stored table of integer dual certificates. A state $s=(a,b,f_i,f_j)$ is admissible when its heights, failure counts, and both acceptance tests satisfy the recipe's finite state conditions; the branch $b_0\in\{0,1\}$ obeys the prescribed top-rank restriction. Then
--
--   $$\forall(s,b_0)\in\mathcal{A}_{8,8},\quad V_{8,8}\bigl(s,b_0;D_{8,8}(\operatorname{key}(s,b_0))\bigr).$$
--
--   Here $V_{i,j}$ is dual validity: the denominator is positive, the extra-demand coefficient is nonpositive, every allowed guard column has a valid height cutoff and is dominated by the dual weights, and the resulting total weighted cost is at most the output loss bound $M_w(i,j)$. This supplies the numerical certificate required by the generic baseline-loss bound at these two ranks.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/BaselineLossChecks/Phase0M08_08.lean lines 44–45; SHA256 10842c12b0e1233137a442edc2d06a95afb8f5db2da2b0470070f22aa8cf4ac3; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_2a.hex_17.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M08_08
import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

theorem SensitivityBaselineLossNumeric.phase0_mcert_8_8 : Certified phase0 input0 output0 8 8 phase0_mdual_8_8 := by sorry
