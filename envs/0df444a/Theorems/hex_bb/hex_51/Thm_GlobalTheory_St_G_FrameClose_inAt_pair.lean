-- Prove2me | Theorems.hex_bb.hex_51.Thm_GlobalTheory_St_G_FrameClose_inAt_pair
-- name    : GlobalTheory.St.G.FrameClose.inAt_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:17:23.868045+00:00
-- url     : https://prove2.me/theorems/bb514861-0217-5093-bbff-2c7a03c684bf
-- title:
--   Frame Close: in At pair
-- statement:
--   The Frame Close construction uses the in At pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjectionMovesTypeVectorsModLevel.lean#L78-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjectionMovesTypeVectorsModLevel.lean#L78-L99

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrameClose
variable {I : AutInst}

theorem GlobalTheory.St.G.FrameClose.inAt_pair {g : ℕ} {β v0 v w : VA I} (hβ : β ∈ I.Lf) (hv : InAt I g g (v0 - v))
    (h0 : ZMod' I g (Formalism.L2.SG.HidaSetting.hA I v0 β))
    (hw : ∃ c : ℕ, Nat.Coprime c g ∧ (c : I.E ⊗[I.F] Af I.F) • w ∈ I.Lf) :
    InAt I g g (Formalism.L2.SG.HidaSetting.hA I v β • w) := by sorry
