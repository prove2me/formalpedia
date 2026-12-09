-- Prove2me | Theorems.hex_bd.hex_28.Thm_GlobalTheory_OrbitNfacTwo_nfac_bound2
-- name    : GlobalTheory.OrbitNfacTwo.nfac_bound2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:41:12.018853+00:00
-- url     : https://prove2.me/theorems/bd280bc5-8a88-5d17-9b68-b9b911c5f39c
-- title:
--   Orbit Nfac Two: nfac bound2
-- statement:
--   The Orbit Nfac Two construction uses the nfac bound2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L112-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L112-L138

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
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

theorem GlobalTheory.OrbitNfacTwo.nfac_bound2 {x b : Frame X.Ψ N} (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ N) (ho : X.IsOrtho (rmul x b))
    (la : Wt X.Ψ N) {R : ℝ}
    (h1 : ∀ τ (i : Fin N), ‖b τ i i‖⁻¹ ≤ R) (h2 : ∀ τ (i : Fin N), ‖b τ i i‖ ≤ R) :
    0 < X.nfac la x ∧ (X.nfac la x)⁻¹ ≤ R ^ (∑ τ, ∑ i, (la τ i).natAbs) := by sorry
