-- Prove2me | Theorems.hex_99.hex_83.Thm_GlobalTheory_CompanionTheory_MuThick_d_pullC_eq_zero
-- name    : GlobalTheory.CompanionTheory.MuThick.d_pullC_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:50.647095+00:00
-- url     : https://prove2.me/theorems/99830213-42f8-5f3a-8628-4171197208ee
-- title:
--   Mu Thick: d pull C eq zero
-- statement:
--   The Mu Thick construction uses the d pull C eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DPullCEqZero.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DPullCEqZero.lean#L12-L15

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_df.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DPullCEqZero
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuThick
universe w w' v u v' u'

theorem GlobalTheory.CompanionTheory.MuThick.d_pullC_eq_zero {R R' : Type} [CommRing R] [CommRing R'] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'} {σ : R →+* R'} (m : CH.Mor F F' σ) (n : ℕ) (b : CH.Cn F n)
    (hb : CH.d F n b = 0) : CH.d F' n (m.pullC n b) = 0 := by sorry
