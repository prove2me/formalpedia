-- Prove2me | Theorems.hex_ae.hex_3c.Thm_UpperTheory_GalN_V_L_wwd
-- name    : UpperTheory.GalN.V.L.wwd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:23:42.063318+00:00
-- url     : https://prove2.me/theorems/ae3cbe1f-9d9a-5ac0-9ad1-349e05ccf2ee
-- title:
--   L: wwd
-- statement:
--   The L construction uses the wwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharpolyConjugation/Wwd.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/CharpolyConjugation/Wwd.lean#L9-L31

import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlfrob
import Definitions.hex_92.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlres
import Definitions.hex_c5.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unliso
import Definitions.hex_90.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Unlwd
import Definitions.hex_c3.hex_44.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wwd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.GalN.V

theorem UpperTheory.GalN.V.L.wwd :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (n : ℕ) (r : G F Ω →* GL (Fin n) (Qbar l)) (ι : Qbar l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 F) ∉ w.asIdeal), Continuous r → (∀ g : ↥(Weil h), deg g = 1 → ∀ α ∈ (wdOf h hl ι r).eig g, ∀ β ∈ (wdOf h hl ι r).eig g, ‖α‖ < ((normV w : ℕ) : ℝ) * ‖β‖) → UnlinkAt r w A := by sorry
