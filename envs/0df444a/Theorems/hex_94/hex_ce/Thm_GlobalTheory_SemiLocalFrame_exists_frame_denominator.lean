-- Prove2me | Theorems.hex_94.hex_ce.Thm_GlobalTheory_SemiLocalFrame_exists_frame_denominator
-- name    : GlobalTheory.SemiLocalFrame.exists_frame_denominator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:47:36.73921+00:00
-- url     : https://prove2.me/theorems/94cecc9d-5087-4f1e-bb6b-4620e21beb36
-- title:
--   Semi Local Frame: exists frame denominator
-- statement:
--   The Semi Local Frame construction uses the exists frame denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsPrincipalIdealRingSemiLoc.lean#L85-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsPrincipalIdealRingSemiLoc.lean#L85-L127

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LocalLattice
noncomputable section
open GlobalTheory GlobalTheory.SemiLocalFrame
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {E}

theorem GlobalTheory.SemiLocalFrame.exists_frame_denominator (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (k : ℕ) (Λ : Submodule (𝓞 E) (Fin k → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (Fin k → E)) = ⊤) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (B : GL (Fin k) E) (c : 𝓞 F), c ∉ v.asIdeal ∧
      (∀ x ∈ Λ, ∀ i, algebraMap F E (c : F) *
        (((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) i ∈
          (algebraMap (𝓞 E) E).range) ∧
      ∀ j, (fun i => algebraMap F E (c : F) * (B : Matrix (Fin k) (Fin k) E) i j) ∈ Λ := by sorry
