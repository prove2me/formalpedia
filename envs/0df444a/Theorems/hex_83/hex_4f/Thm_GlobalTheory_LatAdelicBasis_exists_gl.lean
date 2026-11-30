-- Prove2me | Theorems.hex_83.hex_4f.Thm_GlobalTheory_LatAdelicBasis_exists_gl
-- name    : GlobalTheory.LatAdelicBasis.exists_gl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:48.766032+00:00
-- url     : https://prove2.me/theorems/834f08e5-ed92-56b4-b3de-0497c41bd9db
-- title:
--   Lat Adelic Basis: exists gl
-- statement:
--   The Lat Adelic Basis construction uses the exists gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L107-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L107-L135

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix

theorem GlobalTheory.LatAdelicBasis.exists_gl {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (N : ℕ) (hN : 0 < N) :
    ∃ (k : ℕ) (γ : GL (Fin n) E), Nat.Coprime k N ∧ (∀ j, (fun i => γ.val i j) ∈ L) ∧
      ∀ x ∈ L, ∀ i, ∃ o : 𝓞 E, (k : E) * ((γ⁻¹).val *ᵥ x) i = algebraMap (𝓞 E) E o := by sorry
