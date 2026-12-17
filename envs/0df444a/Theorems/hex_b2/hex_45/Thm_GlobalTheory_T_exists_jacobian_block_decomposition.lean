-- Prove2me | Theorems.hex_b2.hex_45.Thm_GlobalTheory_T_exists_jacobian_block_decomposition
-- name    : GlobalTheory.T.exists_jacobian_block_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:18.327309+00:00
-- url     : https://prove2.me/theorems/b245fe77-fd7b-5bc3-85c9-34a0534b8f72
-- title:
--   T: exists jacobian block decomposition
-- statement:
--   The T construction uses the exists jacobian block decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecompositionStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecompositionStatement.lean#L14-L15

import Mathlib
import Definitions.hex_3d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecomposition
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_a1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecompositionStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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

theorem GlobalTheory.T.exists_jacobian_block_decomposition : ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (n D : ℕ) (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) (G : ∀ a, V n → Matrix (Fin (r a)) (Fin (r a)) ℂ) (z : V n), (∀ a, MContDiffAt ∞ (G a) z) → (∀ a, ∀ᶠ u in 𝓝 z, (G a u).PosDef) → ∃ F : ∀ a, Fin n → Fin n → Matrix (Fin (r a)) (Fin (r a)) ℂ, ∀ u : ∀ a, Low (r a) → ℂ, ∃ (J : Matrix (Fin D) (Fin D) ℂ) (Θ : (Σ a, Fin (r a)) → Matrix (Fin n) (Fin n) ℂ), ‖J.det‖ ^ 2 = ∏ a, jacDens (G a z) (u a) ∧ (∀ (W : Matrix (Fin n) (Fin n) ℂ) (x : Σ a, Fin (r a)), (W * Θ x).trace.re = theta (G x.1 z) (∑ j, ∑ l, W l j • F x.1 j l) (u x.1) x.2) ∧ (∀ x : Σ a, Fin (r a), cHess D (fun v => (BigCell.rootWt ε G x v : ℂ)) (BigCell.pt ε z u) = chg J (BigCell.blk ε (Θ x) fun t => rootDiag 0 x (some t))) ∧ (∀ a, ∑ i, formMat (extTrace (BigCell.stepGram ε G a i) (BigCell.pt ε z u)) = chg J (BigCell.blk ε 0 fun t => bcDiag a (some t))) ∧ ∀ N : Matrix (Fin n) (Fin n) ℂ, chg J (BigCell.blk ε N 0) = BigCell.blk ε N 0 := by sorry
