-- Prove2me | Theorems.hex_bd.hex_f3.Thm_GlobalTheory_TorFinKill_rho_apply_eq_deriv
-- name    : GlobalTheory.TorFinKill.rho_apply_eq_deriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:47:36.609499+00:00
-- url     : https://prove2.me/theorems/bdf3ae7f-051a-590e-a40e-389aaa2106b1
-- title:
--   Tor Fin Kill: rho apply eq deriv
-- statement:
--   The Tor Fin Kill construction uses the rho apply eq deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L37-L43

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFinKill.rho_apply_eq_deriv {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G} (hs : IsMulOn J s)
    {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)} (hρ : IsRightDer J s ρ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (f : smLoc J s) (g : G) :
    (ρ Z f).1 g = deriv (fun τ : ℝ => f.1 (g * lineOf s Z τ)) 0 := by sorry
