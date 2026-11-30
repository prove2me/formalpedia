-- Prove2me | Theorems.hex_8b.hex_a5.Thm_GlobalTheory_LowestTypeDrop_rhoNC_inr
-- name    : GlobalTheory.LowestTypeDrop.rhoNC_inr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:06.393137+00:00
-- url     : https://prove2.me/theorems/8ba54b4e-5f39-5a2d-971a-d06728b4e92b
-- title:
--   Lowest Type Drop: rho NC inr
-- statement:
--   The Lowest Type Drop construction uses the rho NC inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L42-L48

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.rhoNC_inr {p q : ℕ} (S O : List ℚ) (hp : S.length = p) (hq : O.length = q) (i : Fin q) :
    rhoNC (ofBlocks (p := p) (q := q) S O) (.inr i) = rl O S (O.getD i 0) := by sorry
