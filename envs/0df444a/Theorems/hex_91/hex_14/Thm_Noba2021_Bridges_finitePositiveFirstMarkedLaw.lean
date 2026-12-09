-- Prove2me | Theorems.hex_91.hex_14.Thm_Noba2021_Bridges_finitePositiveFirstMarkedLaw
-- name    : Noba2021.Bridges.finitePositiveFirstMarkedLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:34:23.677509+00:00
-- url     : https://prove2.me/theorems/9114059f-d7c4-55a9-8fd5-4066777e3578
-- title:
--   Exact exponential first positive Lévy jump and normalized mark law
-- statement:
--   Transfer finite-rate marked Poisson mixed tails to the underlying actual Lévy jump coordinate and identify the full first-time/first-mark product law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_7f.hex_19.Thm_finiteRateLethalFirstPointTailMarkFactorisationV9
import Theorems.hex_21.hex_6d.Thm_Noba2021_Bridges_levyFirstPositiveClockMarkMeasurable
import Theorems.hex_5d.hex_9b.Thm_Noba2021_Bridges_exponentialMarkProductFromTails
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveFirstMarkedLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : 0<ν univ)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsLevyProcess J P) (hJm : ∀ t, Measurable (J t))
    (C : Ω → ℝ≥0 → Set ℝ → ℕ) (hC : Kyprianou.Ch06.IsMarkedPoissonPointProcess P ν C)
    (hRaw : ∀ᵐ ω ∂P,
      let σ := sInf ((fun t : ℝ≥0 => (t:WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C ω t univ})
      σ=firstAbove J 0 ω ∧ (σ ≠ ⊤ → 0<J (σ.untopD 0) ω ∧ 0<C ω (σ.untopD 0) {J (σ.untopD 0) ω})) :
    let τ (ω : Ω) := firstAbove J 0 ω
    let T (ω : Ω) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
    let L (ω : Ω) := J ((τ ω).untopD 0) ω
    (∀ᵐ ω ∂P, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω) ∧ AEMeasurable T P ∧ AEMeasurable L P ∧
    P.map (fun ω => (T ω,L ω)) = (expMeasure (ν univ).toReal).prod ((ν univ)⁻¹ • ν) := by sorry
