-- Prove2me | Theorems.hex_ac.hex_fd.Thm_GlobalTheory_CompanionTheory_WS_DenInt_inn_eq_zero_of_gt
-- name    : GlobalTheory.CompanionTheory.WS.DenInt.inn_eq_zero_of_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:29.455941+00:00
-- url     : https://prove2.me/theorems/acfd30d0-d4ad-5e13-8265-1cff0da5c319
-- title:
--   Den Int: inn eq zero of gt
-- statement:
--   The Den Int construction uses the inn eq zero of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L74-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L74-L99

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.DenInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WS.DenInt.inn_eq_zero_of_gt {χ : AddChar F Circle} (hχ : IsStd χ) {Ψ : F × F → ℂ} {n : ℤ}
    (hp : ∀ (x y t : F), t ∈ valBall F n → Ψ (x, y + t) = Ψ (x, y)) (u : Fˣ)
    (hu : n + 1 ≤ ord (u : F)) : inn χ Ψ u = 0 := by sorry
