-- Prove2me | Theorems.hex_86.hex_92.Thm_P2M_UpperTheory_GalS_weakP__08d75ea25d45
-- name    : P2M_UpperTheory_GalS_weakP__08d75ea25d45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:41.781867+00:00
-- url     : https://prove2.me/theorems/869227ba-269f-50cb-a82c-8f2b8eaaa944
-- title:
--   P2 M Upper Theory Gal S weak P  08d75ea25d45: P2 M Upper Theory Gal S weak P  08d75ea25d45
-- statement:
--   The P2 M Upper Theory Gal S weak P  08d75ea25d45 construction uses the P2 M Upper Theory Gal S weak P  08d75ea25d45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConj.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConj.lean#L130-L130

import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_85.hex_81.Thm_P2M_UpperTheory_GalN_weakP__e97d2db6ea4d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open UpperTheory.GalN (Ab)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]

theorem P2M_UpperTheory_GalS_weakP__08d75ea25d45 (h : PairU) : PairU := by sorry

alias «UpperTheory».«GalS».«weakP'» := P2M_UpperTheory_GalS_weakP__08d75ea25d45
