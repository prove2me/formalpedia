-- Prove2me | Theorems.hex_d6.hex_5e.Thm_ExtrapolationToy_full_sample_exact
-- name    : ExtrapolationToy.full_sample_exact
-- status  : Proved
-- author  : @zangetsu
-- created : 2026-12-18T01:39:58.323756+00:00
-- url     : https://prove2.me/theorems/d65e5fa1-ef03-5b3e-86c9-9fca62334c8b
-- title:
--   Full samples reach the class optimum
-- statement:
--   With the full domain as samples, the universal learner (argmin over the declared four-machine affine class) achieves exactly the class optimum true error $2$ against the toy target:
--
--   $$\mathrm{trueErr}\ \mathrm{toyTarget}\ (\mathrm{uniLearner}\ \mathrm{toyTarget}\ (\lambda\_ , \mathrm{true})) = 2.$$
--
--   The ideal face of universal extrapolation, at finite toy scale.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/ExtrapolationToy.lean lines 87-88, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/ExtrapolationToy.lean#L87-L88; programme record Run 1541; summary paper v11, doi:10.5281/zenodo.25345243

import Mathlib.Tactic
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy

/-!
# ExtrapolationToy - the universal-extrapolation-edge kernelization AT TOY SCALE
(Room V's named kernel piece after the Levin companion, Run 1540: the
MalignToy/LevinIffToy pattern)

Room V's read banked the HN23 iff's proof mechanics: under no-OWF, a
UNIVERSAL extrapolation algorithm solves the various learning tasks - ONE
learner working for EVERY machine in the declared class. THIS FILE
kernel-checks the edge's SHAPE at toy scale:

THE TOY: the domain `Fin 7`; the declared machine class = FOUR affine
generators `M_j x = a_j x + b_j`; the target = ANY Bool function on the
domain; the UNIVERSAL learner = the empirical-argmin over the declared
class, given a subsample mask.

THE FINDINGS, KERNEL-CHECKED:
- `full_sample_exact`: with the FULL domain as samples, the universal
  learner achieves EXACTLY the class optimum [the empirical error = the
  true error when nothing is unseen] - the universal property's ideal face.
- `partial_slack_real`: there EXISTS a subsample and target where the
  empirical-best is NOT the true-best - the generalization gap is REAL,
  not a proof artifact [the partial-sample face's honest shape].
- `universal_band`: the learner's true error is at most the class optimum
  plus the number of unseen points where the empirical-best's advantage
  could flip - the band, computed.

THE HONEST SCOPE: the SHAPE at toy scale. The real HN23 learner is a
WORST-CASE algorithm exponential in the COMPUTATIONAL DEPTH cd^t(x) =
q^t(x) - K(x) [the LOZ22 coding theorem and the GKLO22 domination
technique] - a complexity-theoretic machinery this toy does NOT model;
the depth wall stays at Room V's read [Run 1540]. NO P=NP OR P!=NP CLAIM.
P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

open ExtrapolationToy

/-! ### 0. THE DECLARED MACHINE CLASS -/










/-! ### 1. THE UNIVERSAL LEARNER -/







/-! ### 2. THE FULL-SAMPLE FACE: EXACT OPTIMUM -/

theorem ExtrapolationToy.full_sample_exact :
    trueErr toyTarget (uniLearner toyTarget (fun _ => true)) = 2 := by sorry
