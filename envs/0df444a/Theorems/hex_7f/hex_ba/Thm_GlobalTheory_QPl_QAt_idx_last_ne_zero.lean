-- Prove2me | Theorems.hex_7f.hex_ba.Thm_GlobalTheory_QPl_QAt_idx_last_ne_zero
-- name    : GlobalTheory.QPl.QAt.idx_last_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:20:13.991694+00:00
-- url     : https://prove2.me/theorems/7fbaf147-0f94-5f8a-983c-8fb2a67c40c9
-- title:
--   QAt: idx last ne zero
-- statement:
--   The QAt construction uses the idx last ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPlaceLastTwoLevelIndicesNeZero.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPlaceLastTwoLevelIndicesNeZero.lean#L21-L27

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceLastTwoLevelIndicesNeZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl

theorem GlobalTheory.QPl.QAt.idx_last_ne_zero : ∀ (D : D7) (c : Comm D) (v : VCom c) (χ : ℕ → (AE D)ˣ →* Circle) (Q : QAt v χ), Q.idx (Q.s + 1) ≠ 0 ∧ Q.idx (Q.s + 1 + 1) ≠ 0 := by sorry
