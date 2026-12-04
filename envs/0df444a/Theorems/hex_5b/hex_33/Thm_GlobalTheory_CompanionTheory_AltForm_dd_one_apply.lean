-- Prove2me | Theorems.hex_5b.hex_33.Thm_GlobalTheory_CompanionTheory_AltForm_dd_one_apply
-- name    : GlobalTheory.CompanionTheory.AltForm.dd_one_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:15:03.3826+00:00
-- url     : https://prove2.me/theorems/5b33a505-1572-5f65-bdb4-b7cb020f383a
-- title:
--   Alt Form: dd one apply
-- statement:
--   The Alt Form construction uses the dd one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L84-L89

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.AltForm.dd_one_apply (f : Co A 1) (s : ComposableArrows C 2) :
    dd 1 f s = tm s f (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone
      - tm s f (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone
      + tm s f (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone := by sorry
