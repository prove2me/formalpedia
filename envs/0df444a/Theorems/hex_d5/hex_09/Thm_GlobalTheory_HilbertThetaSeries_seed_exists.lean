-- Prove2me | Theorems.hex_d5.hex_09.Thm_GlobalTheory_HilbertThetaSeries_seed_exists
-- name    : GlobalTheory.HilbertThetaSeries.seed_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:52:48.118849+00:00
-- url     : https://prove2.me/theorems/d5093f80-94ce-51bc-93be-5219e64b6b72
-- title:
--   Hilbert Theta Series: seed exists
-- statement:
--   The Hilbert Theta Series construction uses the seed exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsSeedThetaLatticeFixedPointFree.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsSeedThetaLatticeFixedPointFree.lean#L12-L27

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_93.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaTranslateIntegralCongruentOneModPrime
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Definitions.hex_40.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSlashEighthRootOfSquareDet
import Definitions.hex_1a.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSeriesHolomorphicQExpansionOfBoundedCoeff
import Definitions.hex_92.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsSeedThetaLatticeFixedPointFree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries

theorem GlobalTheory.HilbertThetaSeries.seed_exists : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime] (ι : Qbar p ≃+* ℂ), p ≠ 2 → ∀ δ : F, IsDel p δ → ∃ θ : Hn F → ℂ, Seed ι δ θ := by sorry
