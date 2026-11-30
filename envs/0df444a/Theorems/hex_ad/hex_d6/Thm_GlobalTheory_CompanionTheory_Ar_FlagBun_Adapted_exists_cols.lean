-- Prove2me | Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_cols
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:35:23.271937+00:00
-- url     : https://prove2.me/theorems/add65f2b-e117-4c36-9f71-6f1ba1e8bd64
-- title:
--   Adapted: exists cols
-- statement:
--   The Adapted construction uses the exists cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L141-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L141-L272

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_cols {r : ℕ} (g : Fin r → Fin r → K)
    (H : ∀ k : Fin r, ∃ D Ee : Fin ((k : ℕ) + 1) → Fin r → K, (∀ l i, D l i ∈ R) ∧ (∀ l i, Ee l i ∈ R) ∧
      (∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) ∧ ∀ l, D l ∈ flagStep K g ((k : ℕ) + 1))
    (k : ℕ) (hk : k ≤ r) :
    ∃ p : Fin r → Fin r → R,
      LinearIndepOn (ResidueField R) (fun a i => residue R (p a i)) {a : Fin r | (a : ℕ) < k} ∧
      ∀ i ≤ k, flagStep K (fun a j => (p a j : K)) i = flagStep K g i := by sorry
