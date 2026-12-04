-- Prove2me | Theorems.hex_8b.hex_dd.Thm_GlobalTheory_HeckeInhabitant_exists_char
-- name    : GlobalTheory.HeckeInhabitant.exists_char
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:11.87859+00:00
-- url     : https://prove2.me/theorems/8bdd65f8-c31a-5665-aa62-5c6928831aeb
-- title:
--   Hecke Inhabitant: exists char
-- statement:
--   The Hecke Inhabitant construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L185-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L185-L262

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeInhabitant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeInhabitant.exists_char (σ : E →ₐ[F] E) {k : ℕ} (hk : ∀ u : (𝓞 E)ˣ, u ^ k = 1)
    {θ : AE F E →+* ℂ} {τ : E →+* ℂ} (hθc : Continuous θ) (hθ : ∀ x, θ (incA F E x) = τ x)
    {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E} (hΦc : Continuous Φ)
    (hι : ∀ x, Φ (incA F E x) = algebraMap E _ x)
    (hint : ∀ y, finPart F E y ∈ intAE F E ↔ ∀ P, Valued.v (Φ y P) ≤ 1) :
    ∃ χ : (AE F E)ˣ →* Circle, IsHeckeChar F E χ ∧ (∀ a : (AF F)ˣ, χ (idF F E a) = 1) ∧
      ∀ x : (AE F E)ˣ, finPart F E (x : AE F E) ∈ intAE F E → finPart F E ((x⁻¹ : (AE F E)ˣ) : AE F E) ∈ intAE F E →
        (χ x : ℂ) = (θ x / θ (cA σ x) / star (θ x / θ (cA σ x))) ^ k := by sorry
