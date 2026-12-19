-- Prove2me | Theorems.hex_70.hex_ec.Thm_UpperTheory_GalN_V_L_wiso
-- name    : UpperTheory.GalN.V.L.wiso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:37:08.288081+00:00
-- url     : https://prove2.me/theorems/70ec5a3d-ac3d-5d0a-b06f-7038d6b54cd0
-- title:
--   L: wiso
-- statement:
--   The L construction uses the wiso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharpolyConjugation/CharpolyConjGlAlt.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharpolyConjugation/CharpolyConjGlAlt.lean#L14-L28

import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlfrob
import Definitions.hex_92.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlres
import Definitions.hex_c5.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unliso
import Definitions.hex_90.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlwd
import Definitions.hex_08.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_CharpolyConjGlAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.GalN.V

theorem UpperTheory.GalN.V.L.wiso :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (n : ℕ) (r : G F Ω →* GL (Fin n) (Qbar l)) (r' : G F Ω →* GL (Fin n) (Qbar l)), RepIso r r' → Unlinked r → Unlinked r' := by sorry
