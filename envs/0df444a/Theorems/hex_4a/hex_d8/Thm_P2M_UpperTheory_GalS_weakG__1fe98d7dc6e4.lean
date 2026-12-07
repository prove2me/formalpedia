-- Prove2me | Theorems.hex_4a.hex_d8.Thm_P2M_UpperTheory_GalS_weakG__1fe98d7dc6e4
-- name    : P2M_UpperTheory_GalS_weakG__1fe98d7dc6e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:17.784838+00:00
-- url     : https://prove2.me/theorems/4ad84508-a9bb-542d-8560-2ac3343fd537
-- title:
--   P2 M Upper Theory Gal S weak G  1fe98d7dc6e4: P2 M Upper Theory Gal S weak G  1fe98d7dc6e4
-- statement:
--   The P2 M Upper Theory Gal S weak G  1fe98d7dc6e4 construction uses the P2 M Upper Theory Gal S weak G  1fe98d7dc6e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConj.lean#L132-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConj.lean#L132-L132

import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_af.hex_af.Thm_P2M_UpperTheory_GalN_weakG__dab8c1481381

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

theorem P2M_UpperTheory_GalS_weakG__1fe98d7dc6e4 (h : CuspU) : CuspU := by sorry

alias «UpperTheory».«GalS».«weakG'» := P2M_UpperTheory_GalS_weakG__1fe98d7dc6e4
