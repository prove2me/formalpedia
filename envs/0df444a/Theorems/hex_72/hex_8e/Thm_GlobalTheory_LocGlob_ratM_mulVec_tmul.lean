-- Prove2me | Theorems.hex_72.hex_8e.Thm_GlobalTheory_LocGlob_ratM_mulVec_tmul
-- name    : GlobalTheory.LocGlob.ratM_mulVec_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:22:34.4687+00:00
-- url     : https://prove2.me/theorems/728eeb54-e81b-5025-9a7a-62d454bf3177
-- title:
--   Loc Glob: rat M mul Vec tmul
-- statement:
--   The Loc Glob construction uses the rat M mul Vec tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceIffCompletion.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceIffCompletion.lean#L11-L17

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.LocGlob.ratM_mulVec_tmul (γ : Matrix (Fin n) (Fin n) E) (a : FiniteAdeleRing (𝓞 F) F) (x : Fin n → E) :
    ratM F γ *ᵥ (fun i => a ⊗ₜ[F] x i) = fun i => a ⊗ₜ[F] (γ *ᵥ x) i := by sorry
