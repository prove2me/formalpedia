-- Prove2me | Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FlagMeas_DetAdj_mul_basisMat_eq
-- name    : GlobalTheory.FlagMeas.DetAdj.mul_basisMat_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:20:33.827277+00:00
-- url     : https://prove2.me/theorems/ce2b003c-843b-57dc-adf1-337b79f0ae0b
-- title:
--   Det Adj: mul basis Mat eq
-- statement:
--   The Det Adj construction uses the mul basis Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetOnStableSubspaceConjTranspose.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetOnStableSubspaceConjTranspose.lean#L8-L22

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_38.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.DetAdj

theorem GlobalTheory.FlagMeas.DetAdj.mul_basisMat_eq {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d ℂ V) (g : Matrix (Fin n) (Fin n) ℂ) (f : V →ₗ[ℂ] V)
    (hf : ∀ v : V, ((f v : V) : Fin n → ℂ) = g *ᵥ (v : Fin n → ℂ)) :
    g * Matrix.of (fun i j => (b j : Fin n → ℂ) i) =
      Matrix.of (fun i j => (b j : Fin n → ℂ) i) * LinearMap.toMatrix b b f := by sorry
