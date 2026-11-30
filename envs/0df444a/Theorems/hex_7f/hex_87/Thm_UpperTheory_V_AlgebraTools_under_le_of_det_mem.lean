-- Prove2me | Theorems.hex_7f.hex_87.Thm_UpperTheory_V_AlgebraTools_under_le_of_det_mem
-- name    : UpperTheory.V.AlgebraTools.under_le_of_det_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:54:25.431388+00:00
-- url     : https://prove2.me/theorems/7f8769ac-c25f-5d5c-a4d0-7ffca5aea63a
-- title:
--   Algebra Tools: under le of det mem
-- statement:
--   The Algebra Tools construction uses the under le of det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetCore.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetCore.lean#L9-L48

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_be.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetLocus
import Definitions.hex_c0.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.under_le_of_det_mem :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra B A] [Algebra.IsIntegral B A] [FaithfulSMul B A]
      (π : P →+* A), Function.Surjective π → relIdeal z m ≤ RingHom.ker π →
      ∀ Z : Ideal B, Z.IsPrime → ringKrullDim P ≤ ringKrullDim (B ⧸ Z) + (Fintype.card ι : ℕ) →
      (∀ Z' : Ideal A, Z'.IsPrime → Z'.comap (algebraMap B A) = Z → ∃ j, π (m j) ∉ Z') →
      ∀ Q' : Ideal A, Q'.IsPrime → π z.det ∈ Q' → Z ≤ Q'.comap (algebraMap B A) := by sorry
