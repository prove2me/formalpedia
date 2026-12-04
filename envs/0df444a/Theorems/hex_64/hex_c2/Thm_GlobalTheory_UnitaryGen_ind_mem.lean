-- Prove2me | Theorems.hex_64.hex_c2.Thm_GlobalTheory_UnitaryGen_ind_mem
-- name    : GlobalTheory.UnitaryGen.ind_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:35:33.700103+00:00
-- url     : https://prove2.me/theorems/64c2b748-fba7-53ca-83d2-123fd7b3d4d3
-- title:
--   Unitary Gen: ind mem
-- statement:
--   The Unitary Gen construction uses the ind mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L92-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L92-L103

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_bf.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.UnitaryGen
variable {R : Type} [CommRing R] (s : R →+* R)

theorem GlobalTheory.UnitaryGen.ind_mem (hs : ∀ x, s (s x) = x) {ζ : R} (hζ : ζ * s ζ = 1) (hζ1 : IsUnit (ζ - 1)) {n : ℕ}
    {d : Fin n → R} (hdu : ∀ k, IsUnit (d k)) (hd : ∀ k, s (d k) = d k) (S : Finset (Fin n))
    (hN : IsUnit (∑ k ∈ S, d k)) :
    vecMulVec (fun k => if k ∈ S then (1 : R) else 0) (fun k => if k ∈ S then d k else 0) ∈ uAlg s (diagonal d) := by sorry
