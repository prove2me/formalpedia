-- Prove2me | Theorems.hex_48.hex_f2.Thm_GlobalTheory_GroupLikeDerivation_exists_supNorm_pow_le
-- name    : GlobalTheory.GroupLikeDerivation.exists_supNorm_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:51:54.612638+00:00
-- url     : https://prove2.me/theorems/48f2cbd2-12d4-520b-b4a9-b0f58a5e69bd
-- title:
--   Group Like Derivation: exists sup Norm pow le
-- statement:
--   The Group Like Derivation construction uses the exists sup Norm pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L101-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L101-L115

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]

theorem GlobalTheory.GroupLikeDerivation.exists_supNorm_pow_le [Module.Finite ↥(intO C) M] [Coalgebra ↥(intO C) M]
    [IsCocomm ↥(intO C) M] {y : WithConv (M →ₗ[↥(intO C)] C)} (hy : IsIntegral ↥(intO C) y) :
    ∃ K : ℝ, ∀ k : ℕ, supNorm (y ^ k) ≤ K := by sorry
