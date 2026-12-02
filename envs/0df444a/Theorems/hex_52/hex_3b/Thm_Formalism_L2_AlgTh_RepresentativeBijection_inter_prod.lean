-- Prove2me | Theorems.hex_52.hex_3b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_inter_prod
-- name    : Formalism.L2.AlgTh.RepresentativeBijection.inter_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:48:09.793472+00:00
-- url     : https://prove2.me/theorems/523bf1b0-2dcb-58cc-ad25-bdd21e2ec1f1
-- title:
--   Representative Bijection: inter prod
-- statement:
--   The Representative Bijection construction uses the inter prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L325-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L325-L345

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd

theorem Formalism.L2.AlgTh.RepresentativeBijection.inter_prod (hH : IsHerm H) (A B : AddSubgroup (M → ℂ)) (α : (M → ℂ) → ℂ) (hα : IsSemiChar H B α)
    (F : (M → ℂ) → ℂ) (hF : F ∈ fixedBy H α A) (hAB : relIdx A B ≠ 0) (z : M' → ℂ) :
    inter H' (fun x => ∏ i, α (sl e i x)) (prodSub e A) (prodSub e B) (fun w => ∏ i, F (sl e i w)) z
      = ∏ i, inter H α A B F (sl e i z) := by sorry
