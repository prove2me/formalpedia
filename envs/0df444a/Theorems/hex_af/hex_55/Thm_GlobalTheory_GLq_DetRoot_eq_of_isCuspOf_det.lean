-- Prove2me | Theorems.hex_af.hex_55.Thm_GlobalTheory_GLq_DetRoot_eq_of_isCuspOf_det
-- name    : GlobalTheory.GLq.DetRoot.eq_of_isCuspOf_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:05:21.152697+00:00
-- url     : https://prove2.me/theorems/af55f749-ec66-52dc-8e2e-4bbcdc40a421
-- title:
--   Det Root: eq of is Cusp Of det
-- statement:
--   The Det Root construction uses the eq of is Cusp Of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterLabelRootOfHarishChandraConstituent.lean#L82-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterLabelRootOfHarishChandraConstituent.lean#L82-L108

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_7f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituent
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetRoot
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.DetRoot.eq_of_isCuspOf_det (L : LabelDatum g) (θ : (ZMod g)ˣ →* ℂˣ) (c : ZMod g) (h : GlobalTheory.GLp.IsCharLab L θ c)
    (P : (ZMod g)[X])
    (hP : IsCuspOf L P (fun y : Gn g 1 => ((θ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ))) : P = X - C c := by sorry
