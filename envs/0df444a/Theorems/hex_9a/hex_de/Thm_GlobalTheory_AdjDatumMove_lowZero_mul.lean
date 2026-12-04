-- Prove2me | Theorems.hex_9a.hex_de.Thm_GlobalTheory_AdjDatumMove_lowZero_mul
-- name    : GlobalTheory.AdjDatumMove.lowZero_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:18.396898+00:00
-- url     : https://prove2.me/theorems/9adebd39-8e55-58de-a764-e7b871722bfc
-- title:
--   Adj Datum Move: low Zero mul
-- statement:
--   The Adj Datum Move construction uses the low Zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L21-L32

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

theorem GlobalTheory.AdjDatumMove.lowZero_mul {G : GL (Fin n) κ} (hG : G ∈ blockTri (blk2 r)) (K : Matrix (Fin r) (Fin r) κ)
    {u : Matrix (Fin n) (Fin r) κ} (hu : LowZero r u) : LowZero r (G.val * u * K) := by sorry
