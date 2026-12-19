-- Prove2me | Theorems.hex_bb.hex_2f.Thm_P2M_UpperTheory_GalN_V_csd0__6306336bf6aa
-- name    : P2M_UpperTheory_GalN_V_csd0__6306336bf6aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:37:24.564054+00:00
-- url     : https://prove2.me/theorems/bb2f4c7b-a3f3-5f9f-9f07-57202d4ed532
-- title:
--   P2 M Upper Theory Gal N V csd0  6306336bf6aa: P2 M Upper Theory Gal N V csd0  6306336bf6aa
-- statement:
--   The P2 M Upper Theory Gal N V csd0  6306336bf6aa construction uses the P2 M Upper Theory Gal N V csd0  6306336bf6aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L62-L62

import Definitions.hex_70.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_UnlAway
import Definitions.hex_66.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_IsAutQ
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}

theorem P2M_UpperTheory_GalN_V_csd0__6306336bf6aa [IsCMField F] (h : IsAutCsdN ι r) : AutCsd0 ι r := by sorry

alias «UpperTheory».«GalN».«V».«csd0'» := P2M_UpperTheory_GalN_V_csd0__6306336bf6aa
