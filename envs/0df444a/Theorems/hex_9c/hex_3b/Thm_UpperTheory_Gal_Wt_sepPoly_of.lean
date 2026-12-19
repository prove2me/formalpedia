-- Prove2me | Theorems.hex_9c.hex_3b.Thm_UpperTheory_Gal_Wt_sepPoly_of
-- name    : UpperTheory.Gal.Wt.sepPoly_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:06:08.020526+00:00
-- url     : https://prove2.me/theorems/9c3bbf2e-c442-5451-935d-158ba3498bef
-- title:
--   Wt: sep Poly of
-- statement:
--   The Wt construction uses the sep Poly of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/SepPoly.lean#L45-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/SepPoly.lean#L45-L126

import Definitions.hex_85.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_DeltaNear
import Definitions.hex_46.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_SepPoly
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
open UpperTheory.Gal.Gen (IsLevel fixedBy)
open UpperTheory.Gal.Wt

theorem UpperTheory.Gal.Wt.sepPoly_of :
    UpperTheory.Gal.Wt.Kapl → UpperTheory.Gal.Wt.SepPoly := by sorry
