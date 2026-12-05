-- Prove2me | Theorems.hex_b0.hex_82.Thm_GlobalTheory_LeviCut_GridScalarProof_kill_pow
-- name    : GlobalTheory.LeviCut.GridScalarProof.kill_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:21.999829+00:00
-- url     : https://prove2.me/theorems/b0821c6a-5d30-5b66-ac27-8b70bf268949
-- title:
--   Grid Scalar Proof: kill pow
-- statement:
--   The Grid Scalar Proof construction uses the kill pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L112-L119

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.kill_pow {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} (he : GlRel N e)
    {i j : ℕ} (hi : i < N) (hj : j < N) (his : i ∈ s) (hjs : j ∉ s) {v : V} (hv : IsWt N e lam v)
    {U : Module.End ℚ V} (hU : U ∈ vanSub N e lam s) (k : ℕ) (hk : 0 < k) : U ((e j i ^ k) v) = 0 := by sorry
