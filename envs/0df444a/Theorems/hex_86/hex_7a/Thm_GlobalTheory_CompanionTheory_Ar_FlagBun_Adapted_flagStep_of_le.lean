-- Prove2me | Theorems.hex_86.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_flagStep_of_le
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.flagStep_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:32:13.29199+00:00
-- url     : https://prove2.me/theorems/867a104a-30eb-5ad4-8c9d-6b0280e21b79
-- title:
--   Adapted: flag Step of le
-- statement:
--   The Adapted construction uses the flag Step of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L132-L139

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.flagStep_of_le {E : Type} [AddCommGroup E] [Module K E] {r : ℕ} (b : Fin r → E) {i : ℕ} (h : r ≤ i) :
    flagStep K b i = flagStep K b r := by sorry
