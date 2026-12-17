-- Prove2me | Theorems.hex_cd.hex_73.Thm_GlobalTheory_T_jacobian_density_hermitian_metrics
-- name    : GlobalTheory.T.jacobian_density_hermitian_metrics
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:21:34.33449+00:00
-- url     : https://prove2.me/theorems/cd73c804-85c5-58b1-b625-26d0067ec14e
-- title:
--   T: jacobian density hermitian metrics
-- statement:
--   The T construction uses the jacobian density hermitian metrics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetricsStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetricsStatement.lean#L14-L15

import Mathlib
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetricsStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacobian_density_hermitian_metrics : ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (d : ℕ) (e : Fin (d + 1) ≃ Option (Σ a, Low (r a))) (G : ∀ a, V 1 → Matrix (Fin (r a)) (Fin (r a)) ℂ) (z : V 1), (∀ a, MContDiffAt ∞ (G a) z) → (∀ a, ∀ᶠ u in 𝓝 z, (G a u).PosDef) → ∃ K : ∀ a, Matrix (Fin (r a)) (Fin (r a)) ℂ, (∀ a, (K a).IsHermitian) ∧ ∀ n : ∀ a, Low (r a) → ℂ, ∃ J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ, ‖J.det‖ ^ 2 = ∏ a, jacDens (G a z) (n a) ∧ (∀ x : Σ a, Fin (r a), cHess (d + 1) (fun v => (rootWt e G x v : ℂ)) (pt e z n) = chg J (diagonal fun j => (rootDiag (fun x => theta (G x.1 z) (K x.1) (n x.1) x.2) x (e j) : ℂ))) ∧ (∀ a, ∑ i, formMat (extTrace (stepGram e G a i) (pt e z n)) = chg J (diagonal fun j => (bcDiag a (e j) : ℂ))) ∧ chg J (diagonal fun j => (baseDiag (e j) : ℂ)) = diagonal fun j => (baseDiag (e j) : ℂ) := by sorry
