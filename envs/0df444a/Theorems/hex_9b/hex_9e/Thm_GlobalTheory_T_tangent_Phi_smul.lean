-- Prove2me | Theorems.hex_9b.hex_9e.Thm_GlobalTheory_T_tangent_Phi_smul
-- name    : GlobalTheory.T.tangent_Phi_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:58:00.859773+00:00
-- url     : https://prove2.me/theorems/9b9eecc6-a09e-5804-bee6-a4a86cdd8af3
-- title:
--   T: tangent Phi smul
-- statement:
--   The T construction uses the tangent Phi smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSmulStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSmulStatement.lean#L11-L12

import Mathlib
import Definitions.hex_bf.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmul
import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_f1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tangent_Phi_smul : ∀ (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M] [IsCentralScalar O M] (A : Over (Sp O)) [GrpObj A] (z : TM O M ⟶ A) (h : zeroSec O M ≫ z = η[A]) (c : O) (w : Wmod A), Phi z h (c • w) = c • Phi z h w := by sorry
