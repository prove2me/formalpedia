-- Prove2me | Theorems.hex_72.hex_d2.Thm_GlobalTheory_HodgeTateGlobal_homog_X_pow
-- name    : GlobalTheory.HodgeTateGlobal.homog_X_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:27.296339+00:00
-- url     : https://prove2.me/theorems/72d24c84-7d88-5222-8ffd-23de36a32b63
-- title:
--   Hodge Tate Global: homog X pow
-- statement:
--   The Hodge Tate Global construction uses the homog X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L102-L104

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7} {N : ℕ}

theorem GlobalTheory.HodgeTateGlobal.homog_X_pow (v : Bool × Rt D.what₂.Tau N) (k : ℕ) :
    (X (Sum.inl v) ^ k : MvPolynomial (Vm D.what₂.Tau N) ℚ).IsWeightedHomogeneous (wt D.what₂.Tau N) k := by sorry
