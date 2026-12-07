-- Prove2me | Theorems.hex_66.hex_e1.Thm_GlobalTheory_DegOneChar_over_of_liesOver
-- name    : GlobalTheory.DegOneChar.over_of_liesOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:30:13.116514+00:00
-- url     : https://prove2.me/theorems/66e1a2b0-e49a-5145-bc8b-bd7541bdf2c8
-- title:
--   Deg One Char: over of lies Over
-- statement:
--   The Deg One Char construction uses the over of lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCharacterSupportBaseChangeLiftDegreeOne.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCharacterSupportBaseChangeLiftDegreeOne.lean#L79-L82

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_6a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LtOneOfContinuous
import Definitions.hex_ce.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientComp
import Definitions.hex_cc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCharacterSupportBaseChangeLiftDegreeOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Matrix GlobalTheory.IsoPull
open GlobalTheory GlobalTheory.DegOneChar
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem GlobalTheory.DegOneChar.over_of_liesOver (e : K ≃+* M) (he : ∀ x, e x = algebraMap K M x) (v : HeightOneSpectrum (𝓞 K))
    (u : HeightOneSpectrum (𝓞 M)) [h : u.asIdeal.LiesOver v.asIdeal] : Over e v u := by sorry
