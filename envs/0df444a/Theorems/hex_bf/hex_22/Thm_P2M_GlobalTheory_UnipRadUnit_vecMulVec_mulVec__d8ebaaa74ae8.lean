-- Prove2me | Theorems.hex_bf.hex_22.Thm_P2M_GlobalTheory_UnipRadUnit_vecMulVec_mulVec__d8ebaaa74ae8
-- name    : P2M_GlobalTheory_UnipRadUnit_vecMulVec_mulVec__d8ebaaa74ae8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:12.414159+00:00
-- url     : https://prove2.me/theorems/bf226808-a348-56eb-998b-81b96f0dbad7
-- title:
--   P2 M Global Theory Unip Rad Unit vec Mul Vec mul Vec  d8ebaaa74ae8: P2 M Global Theory Unip Rad Unit vec Mul Vec mul Vec  d8ebaaa74ae8
-- statement:
--   The P2 M Global Theory Unip Rad Unit vec Mul Vec mul Vec  d8ebaaa74ae8 construction uses the P2 M Global Theory Unip Rad Unit vec Mul Vec mul Vec  d8ebaaa74ae8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairInFirstFlagSpace.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairInFirstFlagSpace.lean#L143-L144

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}

theorem P2M_GlobalTheory_UnipRadUnit_vecMulVec_mulVec__d8ebaaa74ae8 (x φ y : Fin n → ℂ) : vecMulVec x φ *ᵥ y = (φ ⬝ᵥ y) • x := by sorry

alias «GlobalTheory».«UnipRadUnit».«vecMulVec_mulVec'» := P2M_GlobalTheory_UnipRadUnit_vecMulVec_mulVec__d8ebaaa74ae8
