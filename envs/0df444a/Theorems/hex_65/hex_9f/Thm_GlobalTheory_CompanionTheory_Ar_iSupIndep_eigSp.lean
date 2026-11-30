-- Prove2me | Theorems.hex_65.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_iSupIndep_eigSp
-- name    : GlobalTheory.CompanionTheory.Ar.iSupIndep_eigSp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:30.801057+00:00
-- url     : https://prove2.me/theorems/659f37fc-77d7-49a6-954d-45428746f3ff
-- title:
--   Ar: i Sup Indep eig Sp
-- statement:
--   The Ar construction uses the i Sup Indep eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceDecompositionInternal.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceDecompositionInternal.lean#L11-L30

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open Polynomial NumberField

theorem GlobalTheory.CompanionTheory.Ar.iSupIndep_eigSp {Ω E F I : Type} [Field Ω] [CharZero Ω] [AddCommGroup E] [Module Ω E] [Field F] [NumberField F]
    (ρ : 𝓞 F →+* Module.End Ω E) (σ : I → (𝓞 F →+* Ω)) (hσ : Function.Injective σ) :
    iSupIndep fun s => eigSp ρ (σ s) := by sorry
