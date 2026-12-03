-- Prove2me | Theorems.hex_8c.hex_fc.Thm_Formalism_IndefR_Cx_semilin_comp_eq_constr
-- name    : Formalism.IndefR.Cx.semilin_comp_eq_constr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:35.369391+00:00
-- url     : https://prove2.me/theorems/8cfce571-b6a7-567a-babe-ae7f6f9d876b
-- title:
--   Cx: semilin comp eq constr
-- statement:
--   The Cx construction uses the semilin comp eq constr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L27-L35

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef

theorem Formalism.IndefR.Cx.semilin_comp_eq_constr {ι k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module ℂ W]
    {σ : k →+* ℂ} (b : Basis ι k V) (j : V →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun i => j (b i))
    (hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i => j (b i))) (f : V →ₗ[k] V) (x : V) :
    j (f x) = (Basis.mk hli hsp).constr ℂ (fun i => j (f (b i))) (j x) := by sorry
