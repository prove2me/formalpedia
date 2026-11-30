-- Prove2me | Theorems.hex_7e.hex_ec.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmt5Thr_of
-- name    : Formalism.MainNotions.PrimeDegreeVariant.stmt5Thr_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:16.854437+00:00
-- url     : https://prove2.me/theorems/7eec7d0a-e68b-40fa-9e30-3ef2aeab8ac2
-- title:
--   Prime Degree Variant: stmt5 Thr of
-- statement:
--   The Prime Degree Variant construction uses the stmt5 Thr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1770-L1783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1770-L1783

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

theorem Formalism.MainNotions.PrimeDegreeVariant.stmt5Thr_of (Fm : FamP ε) (YF : ProvF Fm)
    (H : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (C : ℝ), GGFromIrreducibility (YF x hx i) C) :
    Adm5F Fm YF → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm3_alt (YF x hx i)) → Conclusion3Family Fm YF → Conclusion4a → LemmaFiveLargeConstants Fm := by sorry
