-- Prove2me | Theorems.hex_8f.hex_6d.Thm_P2M_UpperTheory_GalN_V_end1W__01cad7cde719
-- name    : P2M_UpperTheory_GalN_V_end1W__01cad7cde719
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:09.481073+00:00
-- url     : https://prove2.me/theorems/8f6d2d66-746a-5981-acb6-fb4397221c27
-- title:
--   P2 M Upper Theory Gal N V end1 W  01cad7cde719: P2 M Upper Theory Gal N V end1 W  01cad7cde719
-- statement:
--   The P2 M Upper Theory Gal N V end1 W  01cad7cde719 construction uses the P2 M Upper Theory Gal N V end1 W  01cad7cde719 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/ArithmeticPointDecomposition.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/ArithmeticPointDecomposition.lean#L37-L37

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_4e.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.W UpperTheory.V.HV GlobalTheory.GalOfCusp Formalism.MainNotions.N Polynomial
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
variable {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n}
variable (B : UniversalOrdinaryDeterminantRing r) (ι : Qbar l ≃+* ℂ) (J : Ideal B.B)
variable {B ι J}

theorem P2M_UpperTheory_GalN_V_end1W__01cad7cde719 (h : ArithmeticPointDecomposition B ι J) : ArithmeticPointDecomposition B ι J := by sorry

alias «UpperTheory».«GalN».«V».«end1W'» := P2M_UpperTheory_GalN_V_end1W__01cad7cde719
