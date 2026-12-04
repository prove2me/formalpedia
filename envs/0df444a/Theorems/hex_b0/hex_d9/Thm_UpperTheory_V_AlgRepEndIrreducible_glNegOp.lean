-- Prove2me | Theorems.hex_b0.hex_d9.Thm_UpperTheory_V_AlgRepEndIrreducible_glNegOp
-- name    : UpperTheory.V.AlgRepEndIrreducible.glNegOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:51.435595+00:00
-- url     : https://prove2.me/theorems/b0d98f5d-5a0a-5939-b227-38097d0aa258
-- title:
--   Alg Rep End Irreducible: gl Neg Op
-- statement:
--   The Alg Rep End Irreducible construction uses the gl Neg Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/GlNegOp.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/GlNegOp.lean#L66-L71

import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_48.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_GlNegOp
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

theorem UpperTheory.V.AlgRepEndIrreducible.glNegOp :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (X : Fin n → Fin n → A), Formalism.REAL.GlRel X →
      Formalism.REAL.GlRel (fun i j => -MulOpposite.op (X i j)) ∧
      ∀ x : ℂ, Formalism.REAL.qdet (fun i j => -MulOpposite.op (X i j)) x =
        MulOpposite.op ((-1 : ℂ) ^ n • Formalism.REAL.qdet X ((n : ℂ) - 1 - x)) := by sorry
