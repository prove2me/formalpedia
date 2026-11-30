-- Prove2me | Theorems.hex_4e.hex_03.Thm_Formalism_MainNotions_PrimeDegreeVariant_chainConstantPassage_mono
-- name    : Formalism.MainNotions.PrimeDegreeVariant.chainConstantPassage_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:37:21.954139+00:00
-- url     : https://prove2.me/theorems/4e036288-4824-5c39-84d9-1c96c2f7afef
-- title:
--   Prime Degree Variant: chain Constant Passage mono
-- statement:
--   The Prime Degree Variant construction uses the chain Constant Passage mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1790-L1802
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1790-L1802

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}

theorem Formalism.MainNotions.PrimeDegreeVariant.chainConstantPassage_mono (Fm : FamP ε) {C C' : ℝ} (h : familyChainConstantWith Fm C) (hC : C ≤ C') : familyChainConstantWith Fm C' := by sorry
