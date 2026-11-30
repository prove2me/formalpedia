-- Prove2me | Theorems.hex_92.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_FlagGr_coeff_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.FlagGr.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:23.157792+00:00
-- url     : https://prove2.me/theorems/9275a786-242d-4bed-9db9-f439ebdde6b9
-- title:
--   Flag Gr: coeff eq zero
-- statement:
--   The Flag Gr construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExact.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExact.lean#L14-L22

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagGr
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.FlagGr.coeff_eq_zero {b : Fin r → E} (hb : LinearIndependent Ω b) {s : ℕ} (c : Fin r → Ω)
    (h : ∑ k, c k • b k ∈ flagStep Ω b s) (k : Fin r) (hk : ¬ (k : ℕ) < s) : c k = 0 := by sorry
