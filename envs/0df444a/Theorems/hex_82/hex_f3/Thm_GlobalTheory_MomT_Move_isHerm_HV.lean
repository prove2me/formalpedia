-- Prove2me | Theorems.hex_82.hex_f3.Thm_GlobalTheory_MomT_Move_isHerm_HV
-- name    : GlobalTheory.MomT.Move.isHerm_HV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:58.521774+00:00
-- url     : https://prove2.me/theorems/82f39453-d0da-5bde-a7ee-530510682326
-- title:
--   Move: is Herm HV
-- statement:
--   The Move construction uses the is Herm HV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegOneZpowRound.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegOneZpowRound.lean#L87-L89

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.Move

theorem GlobalTheory.MomT.Move.isHerm_HV {ι : Type} [Fintype ι] {a b : ℕ} (sc : ℝ) : IsHerm (HV (ι := ι) (a := a) (b := b) sc) := by sorry
