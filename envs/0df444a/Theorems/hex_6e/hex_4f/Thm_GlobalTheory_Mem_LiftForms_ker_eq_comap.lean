-- Prove2me | Theorems.hex_6e.hex_4f.Thm_GlobalTheory_Mem_LiftForms_ker_eq_comap
-- name    : GlobalTheory.Mem.LiftForms.ker_eq_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:12:05.100272+00:00
-- url     : https://prove2.me/theorems/6e4f0734-2546-5b7e-8d40-07c436102f3d
-- title:
--   Lift Forms: ker eq comap
-- statement:
--   The Lift Forms construction uses the ker eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L12-L16

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms

theorem GlobalTheory.Mem.LiftForms.ker_eq_comap {M N H W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup W] [Module ℂ W] (f : M →ₗ[ℂ] N) (g : H →ₗ[ℂ] W) (a : M →ₗ[ℂ] H) (b : N →ₗ[ℂ] W) (hb : Function.Injective b)
    (h : ∀ x, b (f x) = g (a x)) : LinearMap.ker f = (LinearMap.ker g).comap a := by sorry
