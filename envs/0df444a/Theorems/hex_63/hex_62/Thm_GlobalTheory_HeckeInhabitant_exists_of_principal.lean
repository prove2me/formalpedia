-- Prove2me | Theorems.hex_63.hex_62.Thm_GlobalTheory_HeckeInhabitant_exists_of_principal
-- name    : GlobalTheory.HeckeInhabitant.exists_of_principal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:31.516656+00:00
-- url     : https://prove2.me/theorems/63624f73-84e1-50f0-ad6a-78e52068c15d
-- title:
--   Hecke Inhabitant: exists of principal
-- statement:
--   The Hecke Inhabitant construction uses the exists of principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L264-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L264-L350

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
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

theorem GlobalTheory.HeckeInhabitant.exists_of_principal (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) [IsPrincipalIdealRing (𝓞 E)] {k : ℕ}
    (hk : ∀ u : (𝓞 E)ˣ, u ^ k = 1) (a : 𝓞 E) (ha : σ (a : E) ^ (2 * k) ≠ (a : E) ^ (2 * k)) :
    ∃ χ : (AE F E)ˣ →* Circle, IsHeckeChar F E χ ∧ (∀ a : (AF F)ˣ, χ (idF F E a) = 1) ∧ χ ≠ 1 ∧
      ∃ P : HeightOneSpectrum (𝓞 E), chiAt σ χ P ≠ 0 ∧ chiAt σ χ P ≠ 1 := by sorry
