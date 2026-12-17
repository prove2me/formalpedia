-- Prove2me | Theorems.hex_81.hex_18.Thm_P2M_GlobalTheory_Core_Mi_LatMatch_mul_mul_div_cancel_left__ca8c2b5a2049
-- name    : P2M_GlobalTheory_Core_Mi_LatMatch_mul_mul_div_cancel_left__ca8c2b5a2049
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:32.006159+00:00
-- url     : https://prove2.me/theorems/8118f9e6-ce01-557e-975c-41212b0d5708
-- title:
--   P2 M Global Theory Core Mi Lat Match mul mul div cancel left  ca8c2b5a2049: P2 M Global Theory Core Mi Lat Match mul mul div cancel left  ca8c2b5a2049
-- statement:
--   The P2 M Global Theory Core Mi Lat Match mul mul div cancel left  ca8c2b5a2049 construction uses the P2 M Global Theory Core Mi Lat Match mul mul div cancel left  ca8c2b5a2049 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameLatticeMembershipCriterion.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameLatticeMembershipCriterion.lean#L40-L41

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_0b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationXiZeroEqOne
import Definitions.hex_c6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameLatticeMembershipCriterion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch

theorem P2M_GlobalTheory_Core_Mi_LatMatch_mul_mul_div_cancel_left__ca8c2b5a2049 {k : Type} [Field k] {c : k} (hc : c ≠ 0) (P X : k) : c * P * (X / c) = P * X := by sorry

alias «GlobalTheory».«Core».«Mi».«LatMatch».«mul_mul_div_cancel_left'» := P2M_GlobalTheory_Core_Mi_LatMatch_mul_mul_div_cancel_left__ca8c2b5a2049
