-- Prove2me | Theorems.hex_92.hex_e7.Thm_GlobalTheory_CompanionTheory_KunGlue_ShDesc_ex_of_equiv
-- name    : GlobalTheory.CompanionTheory.KunGlue.ShDesc.ex_of_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:25:36.499407+00:00
-- url     : https://prove2.me/theorems/92e793b8-1c57-55b8-bcb7-698116a20cac
-- title:
--   Sh Desc: ex of equiv
-- statement:
--   The Sh Desc construction uses the ex of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftedSystemDescends.lean#L37-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftedSystemDescends.lean#L37-L91

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_42.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedSystemDescends
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.ShDesc
universe w
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.KunGlue.ShDesc.ex_of_equiv (P Q : PM.{w} R ι) (e : ∀ S, Q.M S ≃ₗ[R] P.M S)
    (hn : ∀ {S T : Finset ι} (h : S ⊆ T) x, e T (Q.res h x) = P.res h (e S x)) (hP : P.Ex) : Q.Ex := by sorry
