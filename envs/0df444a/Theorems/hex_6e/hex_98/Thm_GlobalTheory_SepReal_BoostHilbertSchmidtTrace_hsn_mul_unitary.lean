-- Prove2me | Theorems.hex_6e.hex_98.Thm_GlobalTheory_SepReal_BoostHilbertSchmidtTrace_hsn_mul_unitary
-- name    : GlobalTheory.SepReal.BoostHilbertSchmidtTrace.hsn_mul_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:01:33.456957+00:00
-- url     : https://prove2.me/theorems/6e981af8-b3f7-408c-861a-bae90fa134cf
-- title:
--   Boost Hilbert Schmidt Trace: hsn mul unitary
-- statement:
--   The Boost Hilbert Schmidt Trace construction uses the hsn mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoostDecompositionNormBoundOfEmbeddingLaws.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoostDecompositionNormBoundOfEmbeddingLaws.lean#L35-L42

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPositiveBlockColumnEqStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoostDecompositionNormBoundOfEmbeddingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.BoostHilbertSchmidtTrace

theorem GlobalTheory.SepReal.BoostHilbertSchmidtTrace.hsn_mul_unitary {m : ℕ} (M U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) : hsn (M * U) = hsn M := by sorry
