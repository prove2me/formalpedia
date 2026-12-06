-- Prove2me | Theorems.hex_c9.hex_8f.Thm_P2M_UpperTheory_Gal_Gen_opOf_smul__b924d8c05de3
-- name    : P2M_UpperTheory_Gal_Gen_opOf_smul__b924d8c05de3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:34.261192+00:00
-- url     : https://prove2.me/theorems/c98f4e0c-6418-5b48-95dd-cda8872dbfe6
-- title:
--   P2 M Upper Theory Gal Gen op Of smul  b924d8c05de3: P2 M Upper Theory Gal Gen op Of smul  b924d8c05de3
-- statement:
--   The P2 M Upper Theory Gal Gen op Of smul  b924d8c05de3 construction uses the P2 M Upper Theory Gal Gen op Of smul  b924d8c05de3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L16-L19

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_a5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_OpOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem P2M_UpperTheory_Gal_Gen_opOf_smul__b924d8c05de3 (c : ℂ) (f : UA E a →₀ ℂ) (φ : UA E a → ℂ) : opOf (RU E a) (c • f) φ = c • opOf (RU E a) f φ := by sorry

alias «UpperTheory».«Gal».«Gen».«opOf_smul'» := P2M_UpperTheory_Gal_Gen_opOf_smul__b924d8c05de3
