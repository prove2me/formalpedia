-- Prove2me | Theorems.hex_c4.hex_24.Thm_UpperTheory_V_AlgRepEndIrreducible_holMul
-- name    : UpperTheory.V.AlgRepEndIrreducible.holMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:07:11.642225+00:00
-- url     : https://prove2.me/theorems/c424c438-25ab-5af7-a8de-0b4f3781ddc4
-- title:
--   Alg Rep End Irreducible: hol Mul
-- statement:
--   The Alg Rep End Irreducible construction uses the hol Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/HolMul.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/HolMul.lean#L42-L52

import Definitions.hex_0e.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_HolEq
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_03.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_HolMul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem UpperTheory.V.AlgRepEndIrreducible.holMul :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (N : Type) [AddCommGroup N] [Module ℂ N] [Module ℝ N] [IsScalarTower ℝ ℂ N] (τ : E →+* ℂ) (L L' : Lie E a →ₗ[ℝ] N),
      (∀ p q : Matrix (Fin a) (Fin a) (Cinf E), (∀ X, L' (toL X) = L (toL (p * X * q))) →
        ∀ x, hol τ L' x = hol τ L (p.map (coord τ) * x * q.map (coord τ))) ∧
      ∀ Y : Matrix (Fin a) (Fin a) (Cinf E), (∀ X, L' (toL X) = L (toL (Y * X - X * Y))) →
        ∀ x, hol τ L' x = hol τ L (Y.map (coord τ) * x - x * Y.map (coord τ)) := by sorry
