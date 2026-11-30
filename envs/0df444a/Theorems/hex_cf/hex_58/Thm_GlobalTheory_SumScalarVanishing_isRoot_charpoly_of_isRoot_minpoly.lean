-- Prove2me | Theorems.hex_cf.hex_58.Thm_GlobalTheory_SumScalarVanishing_isRoot_charpoly_of_isRoot_minpoly
-- name    : GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:13:06.177634+00:00
-- url     : https://prove2.me/theorems/cf58fa82-0ab7-46f9-b5ce-2a95c9e5a2a4
-- title:
--   Sum Scalar Vanishing: is Root charpoly of is Root minpoly
-- statement:
--   The Sum Scalar Vanishing construction uses the is Root charpoly of is Root minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L125-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L125-L158

import Mathlib
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SumScalarVanishing

theorem GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly {F C E : Type} [Field F] [Ring C] [Algebra F C]
    [FiniteDimensional F C] [Algebra.IsCentral F C] [IsSimpleRing C] [Field E] (τ : F →+* E)
    {n : ℕ} (hn : 0 < n) (ρ : C →+* Matrix (Fin n) (Fin n) E)
    (hρ : ∀ a : F, ρ (algebraMap F C a) = Matrix.scalar (Fin n) (τ a)) (x : C) (μ : E)
    (hμ : ((minpoly F x).map τ).IsRoot μ) : (ρ x).charpoly.IsRoot μ := by sorry
