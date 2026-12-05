-- Prove2me | Theorems.hex_8a.hex_c6.Thm_GlobalTheory_LevelHecke_PairToLevel_stabFun_loc
-- name    : GlobalTheory.LevelHecke.PairToLevel.stabFun_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:32.133701+00:00
-- url     : https://prove2.me/theorems/8ac62fc8-b55e-5d9c-b912-8691f0bc9063
-- title:
--   Pair To Level: stab Fun loc
-- statement:
--   The Pair To Level construction uses the stab Fun loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L148-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L148-L168

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.LevelHecke.PairToLevel.stabFun_loc {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) {L1 L2 : Submodule (𝓞 E) (Fin n → E)}
    {M : Type} [AddCommGroup M] [Module (intV E v) M]
    (Λ : Submodule (intV E v) (Fin n → E ⊗[F] v.adicCompletion F)) (f : Λ →ₗ[intV E v] M)
    (y1 y2 : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hy1 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L1 ↔ (y1⁻¹).1 *ᵥ x ∈ Λ)
    (hy2 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 ↔ (y2⁻¹).1 *ᵥ x ∈ Λ)
    (g : GL (Fin n) E) (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime]
    (hN : ∀ a : 𝓞 E, a ∉ P → a ∉ Q → ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ b : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) r = b * a)
    (hP : Formalism.HermitianLatticesTheory.localization₂ P (mulLat g.1 L2) = Formalism.HermitianLatticesTheory.localization₂ P L1)
    (hQ : Formalism.HermitianLatticesTheory.localization₂ Q (mulLat g.1 L2) = Formalism.HermitianLatticesTheory.localization₂ Q L1)
    (hf : ∀ w ∈ L2, g.1 *ᵥ w ∈ L1 → ∀ h1 h2,
      f ⟨(y1⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((g.1 *ᵥ w) a)), h1⟩ =
      f ⟨(y2⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (w a)), h2⟩) :
    y1⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) g * y2 ∈ stabFun Λ f := by sorry
