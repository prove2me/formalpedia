-- Prove2me | Theorems.hex_bc.hex_e4.Thm_P2M_UpperTheory_GalN_V_pureW__47a6a18c6c67
-- name    : P2M_UpperTheory_GalN_V_pureW__47a6a18c6c67
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:16.245507+00:00
-- url     : https://prove2.me/theorems/bce4ae33-f491-5b26-a15c-ec34b3ecb0fc
-- title:
--   P2 M Upper Theory Gal N V pure W  47a6a18c6c67: P2 M Upper Theory Gal N V pure W  47a6a18c6c67
-- statement:
--   The P2 M Upper Theory Gal N V pure W  47a6a18c6c67 construction uses the P2 M Upper Theory Gal N V pure W  47a6a18c6c67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/ArithmeticPointDecomposition.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/ArithmeticPointDecomposition.lean#L17-L17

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem P2M_UpperTheory_GalN_V_pureW__47a6a18c6c67 {ι : PadicAlgCl l ≃+* ℂ} {r : G ℚ Ω →* M4 (PadicAlgCl l)} (h : PureW ι r) : PureW ι r := by sorry

alias «UpperTheory».«GalN».«V».«pureW'» := P2M_UpperTheory_GalN_V_pureW__47a6a18c6c67
