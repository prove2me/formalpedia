-- Prove2me | Theorems.hex_8e.hex_d5.Thm_GlobalTheory_FockDeg_downOp_apply
-- name    : GlobalTheory.FockDeg.downOp_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:25:28.197218+00:00
-- url     : https://prove2.me/theorems/8ed58950-27a7-55ed-b13b-b6788b64a347
-- title:
--   Fock Deg: down Op apply
-- statement:
--   The Fock Deg construction uses the down Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L200-L203

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}

theorem GlobalTheory.FockDeg.downOp_apply (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P : Pol p q r s) :
    downOp M P = ∑ l, ∑ l', (if linePos l then 0 else -M l l') • pderiv l (pderiv l' P) := by sorry
