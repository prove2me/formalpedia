-- Prove2me | Theorems.hex_80.hex_38.Thm_GlobalTheory_TorFinKill_isLeftInv_rho_skew
-- name    : GlobalTheory.TorFinKill.isLeftInv_rho_skew
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T17:50:44.929091+00:00
-- url     : https://prove2.me/theorems/8038aae5-1303-5f64-9fc4-e8dfb401ae96
-- title:
--   Tor Fin Kill: is Left Inv rho skew
-- statement:
--   The Tor Fin Kill construction uses the is Left Inv rho skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L76-L83

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.TorFinKill.isLeftInv_rho_skew {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G} (hs : IsMulOn J s)
    {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)} (hρ : IsRightDer J s ρ) {N : Subgroup G}
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) {f : smLoc J s} (hf : IsLeftInv N f) : IsLeftInv N (ρ Z f) := by sorry
