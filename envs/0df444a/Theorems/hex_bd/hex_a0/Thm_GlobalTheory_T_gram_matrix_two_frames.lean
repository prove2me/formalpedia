-- Prove2me | Theorems.hex_bd.hex_a0.Thm_GlobalTheory_T_gram_matrix_two_frames
-- name    : GlobalTheory.T.gram_matrix_two_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:25.755623+00:00
-- url     : https://prove2.me/theorems/bda092d2-a119-5151-a765-105ff18ca418
-- title:
--   T: gram matrix two frames
-- statement:
--   The T construction uses the gram matrix two frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GramMatrixTwoFramesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GramMatrixTwoFramesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_matrix_two_frames : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (r : ℕ) (b b' : Fin r → 𝔐.Li) (Γ Γ' : Matrix (Fin r) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) Ω) (Tz : Matrix (Fin r) (Fin r) ℂ), HodgeMetric.PolarisedAt 𝔐.t z → 𝔐.M.GramAt 𝔐.t.PP.L z b Γ → 𝔐.M.GramAt 𝔐.t.PP.L z b' Γ' → (∀ q, b' q = ∑ p, T p q • b p) → (∀ p q, ValAt 𝔐.ξ z (T p q) (Tz p q)) → Γ' = Tz.conjTranspose * Γ * Tz := by sorry
