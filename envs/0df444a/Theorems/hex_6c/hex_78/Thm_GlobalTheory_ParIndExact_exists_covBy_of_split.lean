-- Prove2me | Theorems.hex_6c.hex_78.Thm_GlobalTheory_ParIndExact_exists_covBy_of_split
-- name    : GlobalTheory.ParIndExact.exists_covBy_of_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:10.622002+00:00
-- url     : https://prove2.me/theorems/6c787044-edfa-5fb1-aec4-814e4e0ba256
-- title:
--   Par Ind Exact: exists cov By of split
-- statement:
--   The Par Ind Exact construction uses the exists cov By of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L12-L29

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
open TensorProduct

theorem GlobalTheory.ParIndExact.exists_covBy_of_split {L : Type} [PartialOrder L] [WellFoundedLT L] [WellFoundedGT L]
    (Q : L → L → Prop) (hself : ∀ S, ¬ Q S S)
    (hsplit : ∀ S U T, T ≤ U → U ≤ S → Q S T → Q U T ∨ Q S U) :
    ∀ S T, T ≤ S → Q S T → ∃ S' T', T' ⋖ S' ∧ Q S' T' := by sorry
