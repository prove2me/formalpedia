-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_KZ_H3_CocLift_entries_of_gamma
-- name    : GlobalTheory.KZ.H3.CocLift.entries_of_gamma
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:45.51033+00:00
-- url     : https://prove2.me/theorems/68f05447-e4f1-59e5-9536-a6d74126cc33
-- title:
--   Coc Lift: entries of gamma
-- statement:
--   The Coc Lift construction uses the entries of gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPadicCocycleOfCompatiblePolyFamily.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPadicCocycleOfCompatiblePolyFamily.lean#L32-L36

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomogeneousPolyCocycleEqOnCongruenceStatement
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCocycleDiffCoboundaryOfEqOnStatement
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousLiftCompatible
import Definitions.hex_b8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.CocLift
open MvPolynomial CongruenceSubgroup

theorem GlobalTheory.KZ.H3.CocLift.entries_of_gamma {K : ℕ} {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma K) :
    ∀ i j, (((δ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod K) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod K) := by sorry
