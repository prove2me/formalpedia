-- Prove2me | Theorems.hex_c9.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_red_indep
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.red_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:32:32.503337+00:00
-- url     : https://prove2.me/theorems/c997de6e-5032-4466-894e-1628e81b9b15
-- title:
--   Adapted: red indep
-- statement:
--   The Adapted construction uses the red indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L81-L104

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.red_indep {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (D Ee : ι → Fin r → R)
    (h : ∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) :
    LinearIndependent (ResidueField R) (fun l i => residue R (D l i)) := by sorry
