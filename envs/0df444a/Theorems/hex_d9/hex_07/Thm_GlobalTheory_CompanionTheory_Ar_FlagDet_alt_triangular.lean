-- Prove2me | Theorems.hex_d9.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_FlagDet_alt_triangular
-- name    : GlobalTheory.CompanionTheory.Ar.FlagDet.alt_triangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:54.798843+00:00
-- url     : https://prove2.me/theorems/d907abf8-354f-4977-b22a-fdd617691d6e
-- title:
--   Flag Det: alt triangular
-- statement:
--   The Flag Det construction uses the alt triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCechNerveDiagonalIsoZeroOverBase.lean#L10-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCechNerveDiagonalIsoZeroOverBase.lean#L10-L70

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCechNerveDiagonalIsoZeroOverBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagDet

theorem GlobalTheory.CompanionTheory.Ar.FlagDet.alt_triangular {Ω E W : Type} [Field Ω] [AddCommGroup E] [Module Ω E] [AddCommGroup W] [Module Ω W] {s : ℕ}
    (f : E [⋀^Fin s]→ₗ[Ω] W) (v w : Fin s → E) (c : Fin s → Ω)
    (h : ∀ i, v i - c i • w i ∈ Submodule.span Ω (w '' {k | k < i})) :
    f v = (∏ i, c i) • f w := by sorry
