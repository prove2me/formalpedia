-- Prove2me | Theorems.hex_c1.hex_5d.Thm_GlobalTheory_PolCell_kDen_mul_evalR_baseFun
-- name    : GlobalTheory.PolCell.kDen_mul_evalR_baseFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:26.199207+00:00
-- url     : https://prove2.me/theorems/c15dd9a2-5681-5dbc-8266-dc447a9d4e2f
-- title:
--   Pol Cell: k Den mul eval R base Fun
-- statement:
--   The Pol Cell construction uses the k Den mul eval R base Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntFormDominatingPolFanBaseClassMinMeans.lean#L55-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntFormDominatingPolFanBaseClassMinMeans.lean#L55-L86

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DicksonExistsFiniteSubfamilyBelowStatement
import Definitions.hex_c4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrictlyConcavePolFanConeRealFormsStatement
import Definitions.hex_b2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedPsdRationalRadicalConeSubsetIntConeStatement
import Definitions.hex_bb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntFormDominatingPolFanBaseClassMinMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolCell
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolCell.kDen_mul_evalR_baseFun {O : Type} [CommRing O] [Module.Finite ℤ O] [Module O X] [Module.Finite O X]
    [Module.Finite ℤ X] (D : ℕ) (φ : InvFun ℤ) (N n : ℕ) (𝓜 : Finset ℕ) {r : (Fin n → ℤ) →ₗ[ℤ] X}
    (hr : Function.Surjective r) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) :
    (kDen N n 𝓜 : ℝ) * evalR (baseFun O D φ 𝓜) B = D * ((∏ M ∈ 𝓜, ((M : ℝ) + 1) ^ n) * (N * evalR φ B) +
      ∑ M ∈ 𝓜, ((N : ℝ) * ∏ M' ∈ 𝓜.erase M, ((M' : ℝ) + 1) ^ n) *
        ∑ y, classMin M (fun x z => B (r x) (r z)) y) := by sorry
