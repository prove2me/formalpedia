-- Prove2me | Theorems.hex_51.hex_32.Thm_GlobalTheory_MixDens_NormalCoord_normal_coords
-- name    : GlobalTheory.MixDens.NormalCoord.normal_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:15:19.194288+00:00
-- url     : https://prove2.me/theorems/51327d6f-01fe-584c-83a7-7aab3248ab9f
-- title:
--   Normal Coord: normal coords
-- statement:
--   The Normal Coord construction uses the normal coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L235-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L235-L533

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_ca.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityUnipotentProductStatement
import Definitions.hex_99.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatioStatement
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarLogDetSubmatrixCurvatureStatement
import Definitions.hex_1c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionTraceSubmatrixConnectionStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.NormalCoord
variable {m : ℕ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.MixDens.NormalCoord.normal_coords : ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (d : ℕ) (e : Fin (d + 1) ≃ Option (Σ a, Low (r a))) (G : ∀ a, V 1 → Matrix (Fin (r a)) (Fin (r a)) ℂ) (z : V 1), (∀ a, MContDiffAt ∞ (G a) z) → (∀ a, ∀ᶠ u in 𝓝 z, (G a u).PosDef) → ∃ K : ∀ a, Matrix (Fin (r a)) (Fin (r a)) ℂ, (∀ a, (K a).IsHermitian) ∧ ∀ n : ∀ a, Low (r a) → ℂ, ∃ J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ, ‖J.det‖ ^ 2 = ∏ a, jacDens (G a z) (n a) ∧ (∀ x : Σ a, Fin (r a), cHess (d + 1) (fun v => (rootWt e G x v : ℂ)) (pt e z n) = chg J (diagonal fun j => (rootDiag (fun x => theta (G x.1 z) (K x.1) (n x.1) x.2) x (e j) : ℂ))) ∧ (∀ a, ∑ i, formMat (extTrace (stepGram e G a i) (pt e z n)) = chg J (diagonal fun j => (bcDiag a (e j) : ℂ))) ∧ chg J (diagonal fun j => (baseDiag (e j) : ℂ)) = diagonal fun j => (baseDiag (e j) : ℂ) := by sorry
