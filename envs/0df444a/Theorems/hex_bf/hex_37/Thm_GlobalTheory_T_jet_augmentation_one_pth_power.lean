-- Prove2me | Theorems.hex_bf.hex_37.Thm_GlobalTheory_T_jet_augmentation_one_pth_power
-- name    : GlobalTheory.T.jet_augmentation_one_pth_power
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:49.677236+00:00
-- url     : https://prove2.me/theorems/bf375b50-e8e1-5a1c-8487-5ce203c78ed7
-- title:
--   T: jet augmentation one pth power
-- statement:
--   The T construction uses the jet augmentation one pth power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetAugmentationOnePthPowerStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetAugmentationOnePthPowerStatement.lean#L9-L10

import Mathlib
import Definitions.hex_59.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetAugmentationOnePthPower
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetAugmentationOnePthPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jet_augmentation_one_pth_power : ∀ (B : Type) [CommRing B] (p : ℕ) [Fact p.Prime], (p : B) = 0 → ∀ e : Jet B Unit p, (jetAug : Jet B Unit p →ₐ[B] B) e = 1 → ∃ v : B, e ^ p = 1 + dQ B p ^ p * algebraMap B _ (v ^ p) := by sorry
