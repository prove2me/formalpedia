-- Prove2me | Theorems.hex_65.hex_d3.Thm_GlobalTheory_LocSepTie_spehLoc_twist_of_laws
-- name    : GlobalTheory.LocSepTie.spehLoc_twist_of_laws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:43.938115+00:00
-- url     : https://prove2.me/theorems/65d335da-8c2c-51b4-b445-b225a95288e0
-- title:
--   Loc Sep Tie: speh Loc twist of laws
-- statement:
--   The Loc Sep Tie construction uses the speh Loc twist of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationEqOfHeckeAgreementTwistLaws.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationEqOfHeckeAgreementTwistLaws.lean#L24-L38

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_37.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationEqOfHeckeAgreementTwistLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.LocSepTie
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.LocSepTie.spehLoc_twist_of_laws (hC : GlobalTheory.RowTie.CharLaws N A) (p : Part A.CG) (χ : A.CG 1) (w : PlE H)
    (hz : A.lpChar (A.lpZero w) (A.locG χ w) = A.lpZero w) :
    spehLoc N A ⟨p.a, A.tw p.π χ, p.d⟩ w = A.lpChar (spehLoc N A p w) (A.locG χ w) := by sorry
