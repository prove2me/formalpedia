-- Prove2me | Theorems.hex_65.hex_56.Thm_Formalism_IndefR_Cx_finrank_le_cpt
-- name    : Formalism.IndefR.Cx.finrank_le_cpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:25:28.991083+00:00
-- url     : https://prove2.me/theorems/655653a2-58a2-5f5d-abf9-16e24e54c2ac
-- title:
--   Cx: finrank le cpt
-- statement:
--   The Cx construction uses the finrank le cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L50-L62

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.Cx.finrank_le_cpt {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (σ : K →+* ℂ) {n : ℕ}
    (L : (Fin n → ℂ) →ₗ[ℂ] E) (hL : Function.Injective L) (T : Submodule ℂ E) (S : Submodule K (Fin n → K))
    (hS : ∀ x ∈ S, L (cpt σ x) ∈ T) : finrank K S ≤ finrank ℂ (T ⊓ LinearMap.range L : Submodule ℂ E) := by sorry
