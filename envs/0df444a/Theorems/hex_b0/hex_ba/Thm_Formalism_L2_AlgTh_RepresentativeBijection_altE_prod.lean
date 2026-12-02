-- Prove2me | Theorems.hex_b0.hex_ba.Thm_Formalism_L2_AlgTh_RepresentativeBijection_altE_prod
-- name    : Formalism.L2.AlgTh.RepresentativeBijection.altE_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:11:07.532103+00:00
-- url     : https://prove2.me/theorems/b0ba2e66-02fe-5430-85b6-88a101370ed1
-- title:
--   Representative Bijection: alt E prod
-- statement:
--   The Representative Bijection construction uses the alt E prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L288-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L288-L289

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

theorem Formalism.L2.AlgTh.RepresentativeBijection.altE_prod (x y : M' → ℂ) : altE H' x y = ∑ i, altE H (sl e i x) (sl e i y) := by sorry
