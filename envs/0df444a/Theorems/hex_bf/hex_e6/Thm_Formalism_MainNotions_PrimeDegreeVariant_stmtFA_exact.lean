-- Prove2me | Theorems.hex_bf.hex_e6.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtFA_exact
-- name    : Formalism.MainNotions.PrimeDegreeVariant.stmtFA_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:12.351684+00:00
-- url     : https://prove2.me/theorems/bfe6f8e5-5228-540a-b3c1-1599776f1b51
-- title:
--   Prime Degree Variant: stmt FA exact
-- statement:
--   The Prime Degree Variant construction uses the stmt FA exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1860-L1870
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1860-L1870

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

theorem Formalism.MainNotions.PrimeDegreeVariant.stmtFA_exact (Fm : FamP ε) (YF : ProvF Fm) (h1 : Adm1aF Fm YF) :
    Conclusion1Family Fm YF ∧ familyThetaUpInV0 Fm ∧ familyThetaUpInV0Small Fm ∧ familyExactRowOccurrence Fm := by sorry
