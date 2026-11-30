-- Prove2me | Theorems.hex_5e.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_SumEig_sum_embeddings_eq_trace
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig.sum_embeddings_eq_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:43.301356+00:00
-- url     : https://prove2.me/theorems/5e37fe71-3d75-403e-b9dc-327044f594f1
-- title:
--   Sum Eig: sum embeddings eq trace
-- statement:
--   The Sum Eig construction uses the sum embeddings eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEigenProjectionsEqSelf.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEigenProjectionsEqSelf.lean#L11-L32

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_37.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEigenProjectionsEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig.sum_embeddings_eq_trace (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C]
    [Fintype (E →+* C)] (hc : Fintype.card (E →+* C) = Module.finrank ℚ E) (x : E) :
    ∑ s : E →+* C, s x = algebraMap ℚ C (Algebra.trace ℚ E x) := by sorry
