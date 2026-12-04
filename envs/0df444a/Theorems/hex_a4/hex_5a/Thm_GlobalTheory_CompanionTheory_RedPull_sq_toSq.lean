-- Prove2me | Theorems.hex_a4.hex_5a.Thm_GlobalTheory_CompanionTheory_RedPull_sq_toSq
-- name    : GlobalTheory.CompanionTheory.RedPull.sq_toSq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:55:06.278617+00:00
-- url     : https://prove2.me/theorems/a45a335a-38ca-5f7d-a22e-ab8ad2de1085
-- title:
--   Red Pull: sq to Sq
-- statement:
--   The Red Pull construction uses the sq to Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClsEqOfEq.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClsEqOfEq.lean#L31-L38

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_e5.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsEqOfEq
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedPull

theorem GlobalTheory.CompanionTheory.RedPull.sq_toSq {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C C' : Type 1} [Category.{0} C]
    [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R' C'} (mm : SMor Φ Φ' σ) (b : IdF Φ.A) (b' : IdF Φ'.A)
    (ha : mm.Le (IdF.top _) (IdF.top _)) (hb : mm.Le b b') (j : ℕ) (z : CH.H (CH.modF Φ.A) j) :
    (mm.sq ha hb).pull j ((toSq (IdF.top _) b fun _ => rfl).pull j z) =
      (toSq (IdF.top _) b' fun _ => rfl).pull j (mm.o.pull j z) := by sorry
