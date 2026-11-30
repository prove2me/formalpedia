-- Prove2me | Theorems.hex_c9.hex_86.Thm_GlobalTheory_UnipFlagCore_closure_radSet_cocompact
-- name    : GlobalTheory.UnipFlagCore.closure_radSet_cocompact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:39:59.69292+00:00
-- url     : https://prove2.me/theorems/c9866700-2c3d-5479-9d96-972ea7764664
-- title:
--   Unip Flag Core: closure rad Set cocompact
-- statement:
--   The Unip Flag Core construction uses the closure rad Set cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L616-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L616-L691

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ

theorem GlobalTheory.UnipFlagCore.closure_radSet_cocompact {r : ℕ} (C : Matrix (Fin n) (Fin r) E) (hC : LinearIndependent E Cᵀ)
    (h0 : cT (σ : E →+* E) C * J * C = 0) (d : Fin r → ℕ) :
    ∃ K : Set (Subgroup.closure (radSet σ J C d)), IsCompact K ∧
      ∀ m, ∃ γ : Subgroup.closure (radSet σ J C d), HA.mat _ σ J γ.1 ∈ HFin (AF F) σ J ∧ ∃ k ∈ K, m = γ * k := by sorry
