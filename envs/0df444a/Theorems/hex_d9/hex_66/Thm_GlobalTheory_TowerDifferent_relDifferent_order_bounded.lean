-- Prove2me | Theorems.hex_d9.hex_66.Thm_GlobalTheory_TowerDifferent_relDifferent_order_bounded
-- name    : GlobalTheory.TowerDifferent.relDifferent_order_bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:45:27.300498+00:00
-- url     : https://prove2.me/theorems/d9660b7a-8d43-5d7f-b874-5af05b20b4b2
-- title:
--   Tower Different: rel Different order bounded
-- statement:
--   The Tower Different construction uses the rel Different order bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelativeDifferentOrderBoundedAbsoluteRamificatio.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelativeDifferentOrderBoundedAbsoluteRamificatio.lean#L56-L60

import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoefMove
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_2c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxIdealExactPowDvdSpanPrimeStatement
import Definitions.hex_72.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalCharPLocalCardStatement
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMemStatement
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePowStatement
import Definitions.hex_d4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeDifferentOrderBoundedAbsoluteRamificatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.NX Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.CoverRead GlobalTheory.TowerCov GlobalTheory.Member
open scoped TensorProduct Matrix
open Classical
open GlobalTheory GlobalTheory.TowerDifferent

theorem GlobalTheory.TowerDifferent.relDifferent_order_bounded : ∀ (l e : ℕ), l.Prime → ∃ c : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) (la : HeightOneSpectrum (𝓞 L)), la.asIdeal.under (𝓞 K) = p.asIdeal → ((l : ℕ) : 𝓞 L) ∈ la.asIdeal → ((l : ℕ) : 𝓞 L) ∉ la.asIdeal ^ (e + 1) → ¬ la.asIdeal ^ (c + 1) ∣ differentIdeal (𝓞 K) (𝓞 L) := by sorry
