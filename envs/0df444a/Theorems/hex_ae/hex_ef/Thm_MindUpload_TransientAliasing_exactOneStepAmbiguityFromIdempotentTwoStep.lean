-- Prove2me | Theorems.hex_ae.hex_ef.Thm_MindUpload_TransientAliasing_exactOneStepAmbiguityFromIdempotentTwoStep
-- name    : MindUpload.TransientAliasing.exactOneStepAmbiguityFromIdempotentTwoStep
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T18:35:19.303835+00:00
-- url     : https://prove2.me/theorems/aeef3e76-2e95-515d-bfc6-9f13aed18c90
-- title:
--   Exact hidden one-tick transients with idempotent two-tick observations
-- statement:
--   A synthetic linear state-evolution assay cannot expose the intermediate state after one tick. It recovers full-state operators at two and three ticks, denoted by $P$ and $T$, respectively. The two-tick operator is idempotent: $P^2=P$. This is a specific idealization of a circuit whose fast transient has settled by the first accessible readout. The unknown stationary one-tick operator is $X$; operator multiplication is composition, not pointwise multiplication.
--
--   Prove the following exact classification:
--   $$
--   X^2=P,\ X^3=T
--   \quad\Longleftrightarrow\quad
--   T^2=P,\ TP=PT=T,\quad
--   X=T+D\ \text{for some }D\text{ with }PD=DP=D^2=0.
--   $$
--   Consequently the algebraic checks on $P,T$ decide whether a one-step fit exists, and the remaining ambiguity is a square-zero transient supported on the unobserved complement of the projector. For linear state maps it vanishes on the image of $P$ and takes values in the kernel of $P$. The Lean statement works in an arbitrary unital ring, including square matrices. The question does not assume or infer the idempotence of biological data, or cover partial-state, noisy, or time-varying observations.
-- source:
--   https://mind-upload.com/projects/theory/

import Mathlib.Algebra.Ring.Basic

namespace MindUpload.TransientAliasing

theorem exactOneStepAmbiguityFromIdempotentTwoStep
    {R : Type*} [Ring R] (P T X : R) (hP : P * P = P) :
    (X * X = P ∧ (X * X) * X = T) ↔
      (T * T = P ∧ T * P = T ∧ P * T = T ∧
        ∃ D : R, X = T + D ∧ P * D = 0 ∧ D * P = 0 ∧ D * D = 0) := by sorry

end MindUpload.TransientAliasing
