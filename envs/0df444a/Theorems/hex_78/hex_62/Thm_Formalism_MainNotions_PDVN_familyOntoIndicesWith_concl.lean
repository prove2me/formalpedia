-- Prove2me | Theorems.hex_78.hex_62.Thm_Formalism_MainNotions_PDVN_familyOntoIndicesWith_concl
-- name    : Formalism.MainNotions.PDVN.familyOntoIndicesWith.concl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:40.759209+00:00
-- url     : https://prove2.me/theorems/78629c4f-1600-5017-9b32-6f2086e5c16a
-- title:
--   family Onto Indices With: concl
-- statement:
--   The family Onto Indices With construction uses the concl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L688-L699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L688-L699

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (OF : ONObjF Fm)
variable {Fm OF}

theorem Formalism.MainNotions.PDVN.familyOntoIndicesWith.concl {C : ℝ} (h : familyOntoIndicesWith Fm OF C)
    (hg : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      DomON (Fm.D x i) (Fm.L x i) (Fm.parT x hx i).nWn (Fm.parT x hx i).CP ∧ Formalism.MainNotions.TwConjAt (Fm.D x i) (Fm.ex x hx i).nch ∧ TraceLatticeInclusion (Fm.D x i) (OF x hx i).X.I.E (OF x hx i).T ∧
        Formalism.MainNotions.TwGoodAt (Fm.D x i) (Fm.ex x hx i).nch (OF x hx i).X.I) :
    ∃ x0 : ℝ, ∀ x (_ : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ONTw (Fm.D x i) (Fm.L x i) C ∧ ONTwJ (Fm.D x i) (Fm.L x i) C := by sorry
