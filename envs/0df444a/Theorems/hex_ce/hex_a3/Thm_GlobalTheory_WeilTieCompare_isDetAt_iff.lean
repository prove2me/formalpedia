-- Prove2me | Theorems.hex_ce.hex_a3.Thm_GlobalTheory_WeilTieCompare_isDetAt_iff
-- name    : GlobalTheory.WeilTieCompare.isDetAt_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:02.662664+00:00
-- url     : https://prove2.me/theorems/cea328c8-1a69-5369-a9c8-b4d0b1ad3ef1
-- title:
--   Weil Tie Compare: is Det At iff
-- statement:
--   The Weil Tie Compare construction uses the is Det At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSplitIdemIff.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSplitIdemIff.lean#L155-L157

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilTieCompare.isDetAt_iff {e : AE D} (he : IsIdempotentElem e) (V : HSp D) (g : GA D V) (x : (AE D)ˣ) :
    IsDetAt e V g x ↔ x = HeisenbergWeilMatrices.atIdem he (HeisenbergWeilMatrices.detA V g) := by sorry
