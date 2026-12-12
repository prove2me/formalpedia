-- Prove2me | Theorems.hex_91.hex_13.Thm_MindUploadingTheory_joint_linear_target_recovery_iff
-- name    : MindUploadingTheory.joint_linear_target_recovery_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:47:14.748528+00:00
-- url     : https://prove2.me/theorems/91139e7a-6f79-540c-86db-c875bfe2acdc
-- title:
--   Joint linear measurements recover the target exactly
-- statement:
--   For any nonnegative state, observation, target and modality dimensions n,m,r,k, a linear decoder of all k linear measurement vectors recovers Kx for every state x if and only if every state direction invisible to every measurement is also invisible to K. Zero dimensions, including no measurements, are included.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K12; A13-L1; D01-L1; D02-L1. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Group.Basic

namespace MindUploadingTheory

theorem joint_linear_target_recovery_iff
    {n m r k : ℕ}
    (O : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin r) (Fin n) ℝ) :
    (∃ D : (Fin k → Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ),
      ∀ x : Fin n → ℝ, D (fun i => (O i).mulVec x) = K.mulVec x) ↔
    (∀ v : Fin n → ℝ,
      (∀ i : Fin k, (O i).mulVec v = 0) → K.mulVec v = 0) := by sorry

end MindUploadingTheory
