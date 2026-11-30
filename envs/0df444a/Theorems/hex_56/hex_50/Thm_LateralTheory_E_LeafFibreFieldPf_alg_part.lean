-- Prove2me | Theorems.hex_56.hex_50.Thm_LateralTheory_E_LeafFibreFieldPf_alg_part
-- name    : LateralTheory.E.LeafFibreFieldPf.alg_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:04.947922+00:00
-- url     : https://prove2.me/theorems/56509908-d4fb-56c2-96eb-122d29550545
-- title:
--   Leaf Fibre Field Pf: alg part
-- statement:
--   The Leaf Fibre Field Pf construction uses the alg part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFibreFieldPf.lean#L9-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFibreFieldPf.lean#L9-L94

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_a1.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafFibreFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafFibreFieldPf
open Cardinal IntermediateField

theorem LateralTheory.E.LeafFibreFieldPf.alg_part (k K : Type) [Field k] [Field K] [Algebra k K] (S : Finset K)
    (hgen : IntermediateField.adjoin k (S : Set K) = ⊤) (d : ℕ) (hd : Algebra.trdeg k K = d + 1) :
    ∃ (F : IntermediateField k K) (s : Finset F) (t : K), s.card ≤ d ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (s : Set F)) F ∧ Transcendental F t ∧
      FiniteDimensional (IntermediateField.adjoin F {t}) K := by sorry
