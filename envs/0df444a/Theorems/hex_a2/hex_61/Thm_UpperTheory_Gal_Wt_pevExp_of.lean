-- Prove2me | Theorems.hex_a2.hex_61.Thm_UpperTheory_Gal_Wt_pevExp_of
-- name    : UpperTheory.Gal.Wt.pevExp_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:01:35.949894+00:00
-- url     : https://prove2.me/theorems/a261ea64-e82e-5ed9-bc1d-a491c3b54665
-- title:
--   Wt: pev Exp of
-- statement:
--   The Wt construction uses the pev Exp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/PevExp.lean#L91-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/PevExp.lean#L91-L118

import Definitions.hex_85.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_DeltaNear
import Definitions.hex_1e.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_PevExp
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

theorem UpperTheory.Gal.Wt.pevExp_of :
    UpperTheory.Gal.Wt.ExpBasic → UpperTheory.Gal.Wt.PevExp := by sorry
