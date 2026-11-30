-- Prove2me | Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_PrimeDegreeVariant_lemmaFiveUniform_of
-- name    : Formalism.MainNotions.PrimeDegreeVariant.lemmaFiveUniform_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:50.720067+00:00
-- url     : https://prove2.me/theorems/78ed0905-3ef1-5288-bdd0-9b96edc2944e
-- title:
--   Prime Degree Variant: lemma Five Uniform of
-- statement:
--   The Prime Degree Variant construction uses the lemma Five Uniform of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1806-L1809
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1806-L1809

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

theorem Formalism.MainNotions.PrimeDegreeVariant.lemmaFiveUniform_of (Fm : FamP ε) (h : LemmaFiveLargeConstants Fm) (hk : familyChainConstantPassage Fm) : FamilyLemmaFiveUniform Fm := by sorry
