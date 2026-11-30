-- Prove2me | Theorems.hex_d6.hex_51.Thm_GlobalTheory_CompanionTheory_IdemLift_eq_of_sub_mem_jacobson
-- name    : GlobalTheory.CompanionTheory.IdemLift.eq_of_sub_mem_jacobson
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:45.000261+00:00
-- url     : https://prove2.me/theorems/d651bfb0-1576-5ca3-a098-a26815e61c4f
-- title:
--   Idem Lift: eq of sub mem jacobson
-- statement:
--   The Idem Lift construction uses the eq of sub mem jacobson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftIdempotentAdicComplete.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftIdempotentAdicComplete.lean#L30-L37

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftIdempotentAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemLift

theorem GlobalTheory.CompanionTheory.IdemLift.eq_of_sub_mem_jacobson {R : Type*} [CommRing R] {a b : R}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : a - b ∈ Ideal.jacobson (⊥ : Ideal R)) : a = b := by sorry
