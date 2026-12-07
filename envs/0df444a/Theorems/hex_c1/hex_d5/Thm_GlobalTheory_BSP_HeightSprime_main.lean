-- Prove2me | Theorems.hex_c1.hex_d5.Thm_GlobalTheory_BSP_HeightSprime_main
-- name    : GlobalTheory.BSP.HeightSprime.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:08:59.883774+00:00
-- url     : https://prove2.me/theorems/c1d516b2-5591-55ce-8c9a-35e0c7def3ba
-- title:
--   Height Sprime: main
-- statement:
--   The Height Sprime construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BasisDvdTauPowLPowAinf.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BasisDvdTauPowLPowAinf.lean#L15-L53

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedPeriodsDiscAinfStatement
import Definitions.hex_90.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NullPowerSeriesOfNullAinfMulStatement
import Definitions.hex_6d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExistsAdicSumOfNullFamilyStatement
import Definitions.hex_a4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfJAdicLimitEqDiscSumStatement
import Definitions.hex_c2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisDvdTauPowLPowAinf
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_BSP_AinfTopBasis_main
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_BSP_BddDen_main
import Theorems.hex_cc.hex_ca.Thm_GlobalTheory_ClosedStatement_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightSprime

theorem GlobalTheory.BSP.HeightSprime.main : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l) (hτ : bk.IsPer τ) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (hρ : ∀ g, IsUnit (ρ g)) (s : Seed bk d ρ τ) (Y : Matrix (Fin d) (Fin d) (Ainf l)), IsUnit (Y.map (inclW l)) → (∀ y, (fun y : Fin d → Ainf l => ∃ x : Fin d → bk.DS bk.ρ₀, ∀ j : bk.DS bk.ρ₀ →+* bk.DA bk.ρ₀, IsDiscMap bk.ev j → s.W *ᵥ (fun a => j (x a)) = fun a => bk.iA (y a)) y ↔ ∃ c : Fin d → bk.S, y = Y *ᵥ fun a => bk.ev (c a)) → ∃ (k : ℕ) (S' : Matrix (Fin d) (Fin d) (Ainf l)), Y * S' = ((l : Ainf l) ^ k * τ ^ (2 * s.N)) • (1 : Matrix (Fin d) (Fin d) (Ainf l)) := by sorry
