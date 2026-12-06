-- Prove2me | Theorems.hex_a7.hex_1f.Thm_UpperTheory_V_AlgRepEndIrreducible_alphaAbs
-- name    : UpperTheory.V.AlgRepEndIrreducible.alphaAbs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:08:59.134314+00:00
-- url     : https://prove2.me/theorems/a71fe274-259a-59c8-a895-f298e5c7786d
-- title:
--   Alg Rep End Irreducible: alpha Abs
-- statement:
--   The Alg Rep End Irreducible construction uses the alpha Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/AlphaAbs.lean#L60-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/AlphaAbs.lean#L60-L117

import Definitions.hex_41.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TelML
import Definitions.hex_48.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TelSum
import Definitions.hex_d8.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TelGrp
import Definitions.hex_a7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TelDer
import Definitions.hex_f2.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_EpsGrp
import Definitions.hex_c6.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_EpsDer
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_61.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlphaAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct

theorem UpperTheory.V.AlgRepEndIrreducible.alphaAbs :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M) (arg : Fin n → ℂ),
      (∀ x y, Commute (A x) (B y)) →
      ∃ α : (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] M) →ₗ[ℂ] M,
        (∀ (m : M) (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] M), (∀ x, f x = A x m + B x m) →
          α f = Formalism.HermitianLatticeCounting.P.doublyAntisymmetrizedProduct (fun i j => A (Matrix.single i j 1)) arg m -
            (Formalism.HermitianLatticeCounting.P.doublyAntisymmetrizedProduct (fun i j => -MulOpposite.op (B (Matrix.single i j 1))) arg).unop m) ∧
        (∀ (κ : Module.End ℂ M) (g g' : Matrix (Fin n) (Fin n) ℂ), g' * g = 1 → (∀ x, κ * A x = A (g * x * g') * κ) →
          (∀ x, κ * B x = B (g * x * g') * κ) → ∀ f f' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] M,
            (∀ x, κ (f x) = f' (g * x * g')) → κ (α f) = α f') ∧
        ∀ (D : Module.End ℂ M) (y : Matrix (Fin n) (Fin n) ℂ), (∀ x, D * A x - A x * D = A (y * x - x * y)) →
          (∀ x, D * B x - B x * D = B (y * x - x * y)) → ∀ f f' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] M,
            (∀ x, D (f x) = f' x + f (y * x - x * y)) → D (α f) = α f' := by sorry
