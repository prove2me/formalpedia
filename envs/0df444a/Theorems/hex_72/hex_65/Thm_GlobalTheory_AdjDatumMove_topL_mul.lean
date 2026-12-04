-- Prove2me | Theorems.hex_72.hex_65.Thm_GlobalTheory_AdjDatumMove_topL_mul
-- name    : GlobalTheory.AdjDatumMove.topL_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:24.958546+00:00
-- url     : https://prove2.me/theorems/7265cbe7-7564-5f2e-9b88-c1e4a120f3b0
-- title:
--   Adj Datum Move: top L mul
-- statement:
--   The Adj Datum Move construction uses the top L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L45-L65

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.AdjDatumMove.topL_mul (hr : r ≤ n) {G : GL (Fin n) κ} (hG : G ∈ blockTri (blk2 r)) (K : Matrix (Fin r) (Fin r) κ)
    {u : Matrix (Fin n) (Fin r) κ} (hu : LowZero r u) :
    topL r (G.val * u * K) = (upperLeftBlock hr G).val * topL r u * K := by sorry
