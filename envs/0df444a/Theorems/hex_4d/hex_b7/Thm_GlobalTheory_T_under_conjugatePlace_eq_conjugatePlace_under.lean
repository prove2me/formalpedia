-- Prove2me | Theorems.hex_4d.hex_b7.Thm_GlobalTheory_T_under_conjugatePlace_eq_conjugatePlace_under
-- name    : GlobalTheory.T.under_conjugatePlace_eq_conjugatePlace_under
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:35.658019+00:00
-- url     : https://prove2.me/theorems/4db70cae-1152-5de7-b205-5b044e531352
-- title:
--   T: under conjugate Place eq conjugate Place under
-- statement:
--   The T construction uses the under conjugate Place eq conjugate Place under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnderConjugatePlaceEqConjugatePlaceUnderStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnderConjugatePlaceEqConjugatePlaceUnderStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnderConjugatePlaceEqConjugatePlaceUnder
import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnderConjugatePlaceEqConjugatePlaceUnderStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.under_conjugatePlace_eq_conjugatePlace_under : ∀ (K M : Type) [Field K] [NumberField K] [IsCMField K] [Field M] [NumberField M] [IsCMField M] [Algebra K M] (w : HeightOneSpectrum (𝓞 M)), (UpperTheory.V.Af.Bc.cPl w).under (𝓞 K) = UpperTheory.V.Af.Bc.cPl (w.under (𝓞 K)) := by sorry
