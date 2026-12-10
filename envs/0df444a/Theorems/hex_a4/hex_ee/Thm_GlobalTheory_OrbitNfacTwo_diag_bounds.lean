-- Prove2me | Theorems.hex_a4.hex_ee.Thm_GlobalTheory_OrbitNfacTwo_diag_bounds
-- name    : GlobalTheory.OrbitNfacTwo.diag_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:31:24.69134+00:00
-- url     : https://prove2.me/theorems/a4ee075c-b25f-5ab5-b2a6-f9f354061a38
-- title:
--   Orbit Nfac Two: diag bounds
-- statement:
--   The Orbit Nfac Two construction uses the diag bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L53-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L53-L110

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt hermC bchar)
open scoped Matrix
open GlobalTheory GlobalTheory.OrbitNfacTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (X : Data E N)

theorem GlobalTheory.OrbitNfacTwo.diag_bounds {x b : Frame X.Ψ N} (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ N) (ho : X.IsOrtho (rmul x b))
    (τ : X.Ψ) {P Q K : ℝ}
    (hP : ∀ (d : Fin N) (ρ : E →+* ℂ) (k : ℕ), ‖perFr X x (Pi.single d 1) ρ k‖ ≤ P)
    (hQ : ∀ d : Fin N, 1 + X.maj x τ (Data.emb τ.1 (Pi.single d 1)) ≤ Q)
    (hK : ∀ d c : Fin N, ‖τ.1 (X.Gm⁻¹ d c)‖ ≤ K) (i : Fin N) :
    (X.p0 ≤ (i : ℕ) → ‖b τ i i‖ ≤ N * (P * (N * (Q * K)))) ∧
    ((i : ℕ) < X.p0 → ‖b τ i i‖⁻¹ ≤ N * (Q * (N * (P * K)))) := by sorry
