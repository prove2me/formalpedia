-- Prove2me | Theorems.hex_a1.hex_66.Thm_GlobalTheory_OrbitNfacTwo_hermC_col_norm
-- name    : GlobalTheory.OrbitNfacTwo.hermC_col_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:31:53.387484+00:00
-- url     : https://prove2.me/theorems/a16650a3-d031-58bc-98ef-69c32264b24f
-- title:
--   Orbit Nfac Two: herm C col norm
-- statement:
--   The Orbit Nfac Two construction uses the herm C col norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L13-L27

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.OrbitNfacTwo.hermC_col_norm {y : Frame X.Ψ N} (ho : X.IsOrtho y) (τ : X.Ψ) (hdet : (mat y τ).det ≠ 0)
    (u : Fin N → ℂ) (i : Fin N) : ‖hermC τ.1 X.Gm (col (mat y τ) i) u‖ = ‖((mat y τ)⁻¹ *ᵥ u) i‖ := by sorry
