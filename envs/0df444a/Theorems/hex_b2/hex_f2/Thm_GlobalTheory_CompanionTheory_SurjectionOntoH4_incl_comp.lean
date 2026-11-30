-- Prove2me | Theorems.hex_b2.hex_f2.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_comp
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.incl_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:01.731495+00:00
-- url     : https://prove2.me/theorems/b2f23258-4e48-540e-a845-1d338443b76f
-- title:
--   Surjection Onto H4: incl comp
-- statement:
--   The Surjection Onto H4 construction uses the incl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L180-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L180-L189

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.incl_comp {M M' M'' : AddSubmonoid (Gam n d)} (h : M ≤ M') (h' : M' ≤ M'') :
    (incl (K := K) h').comp (incl h) = incl (h.trans h') := by sorry
