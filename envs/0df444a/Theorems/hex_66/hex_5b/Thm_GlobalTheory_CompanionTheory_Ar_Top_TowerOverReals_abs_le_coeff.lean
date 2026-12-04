-- Prove2me | Theorems.hex_66.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_abs_le_coeff
-- name    : GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals.abs_le_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:16.147636+00:00
-- url     : https://prove2.me/theorems/665bc694-f96e-57b5-bfc3-a87678d134d2
-- title:
--   Tower Over Reals: abs le coeff
-- statement:
--   The Tower Over Reals construction uses the abs le coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerI1.lean#L45-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerI1.lean#L45-L67

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_4c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerI1
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals.abs_le_coeff (d : ℕ) (Φ : RPA Ψ N →ₗ[ℝ] ℝ) (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ)
    (h : ∀ (lam : Wt Ψ N) (s : ℝ), (n : ℝ) * Φ (linA lam s ^ d) = eval (PB.gapS (fun x => lam x.1 x.2) (s / k)) Q)
    (m : Option (Ψ × Fin N) →₀ ℕ) (hm : m.degree = d) :
    |Φ (monomial m 1)| ≤ |coeff m (PB.toWtS Q)| := by sorry
