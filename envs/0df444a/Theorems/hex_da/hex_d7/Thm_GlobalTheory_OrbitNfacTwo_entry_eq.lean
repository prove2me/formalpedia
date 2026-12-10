-- Prove2me | Theorems.hex_da.hex_d7.Thm_GlobalTheory_OrbitNfacTwo_entry_eq
-- name    : GlobalTheory.OrbitNfacTwo.entry_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:31:42.811896+00:00
-- url     : https://prove2.me/theorems/dad7ce92-2258-5d5f-9882-9be6f84b4517
-- title:
--   Orbit Nfac Two: entry eq
-- statement:
--   The Orbit Nfac Two construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean#L29-L51

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_6c.Thm_GlobalTheory_RiemannForm_entry_eq
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.OrbitNfacTwo.entry_eq (τ : X.Ψ) (z : Fin N → ℂ) (c : Fin N) :
    z c = ∑ d, hermC τ.1 X.Gm z (Data.emb τ.1 (Pi.single d 1)) * τ.1 (X.Gm⁻¹ d c) := by sorry
