-- Prove2me | Theorems.hex_ac.hex_97.Thm_P2M_UpperTheory_GalN_V_mkQ__77a36130f1cb
-- name    : P2M_UpperTheory_GalN_V_mkQ__77a36130f1cb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:27:28.329106+00:00
-- url     : https://prove2.me/theorems/ac975443-bad4-50fd-ab78-6bb7dfe71bdb
-- title:
--   P2 M Upper Theory Gal N V mk Q  77a36130f1cb: P2 M Upper Theory Gal N V mk Q  77a36130f1cb
-- statement:
--   The P2 M Upper Theory Gal N V mk Q  77a36130f1cb construction uses the P2 M Upper Theory Gal N V mk Q  77a36130f1cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IsAutomorphicOverImagQuad.lean#L70-L71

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
omit [NumberField F]

theorem P2M_UpperTheory_GalN_V_mkQ__77a36130f1cb (h : IsAutomorphicOverImagQuad ι r) (u : Continuous r → WitQ ι r) : IsAutQN ι r := by sorry

alias «UpperTheory».«GalN».«V».«mkQ'» := P2M_UpperTheory_GalN_V_mkQ__77a36130f1cb
