-- Prove2me | Theorems.hex_5e.hex_77.Thm_GlobalTheory_TwV_locSp_reindex
-- name    : GlobalTheory.TwV.locSp_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:04.121486+00:00
-- url     : https://prove2.me/theorems/5e77842b-b43a-59d6-8f5e-05f371e746dd
-- title:
--   Tw V: loc Sp reindex
-- statement:
--   The Tw V construction uses the loc Sp reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColSpanMapMulVecLin.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColSpanMapMulVecLin.lean#L21-L26

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_9c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColSpanMapMulVecLin
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_05.hex_3b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.locSp_reindex : ∀ {E : Type} [Field E] [NumberField E] (σ : E →+* E) (W K : Type) [CommRing W] [Field K] [Algebra W K] (ρ : E →+* K) {n N : ℕ} (h : n = N) (J : Matrix (Fin N) (Fin N) E) (B : GL (Fin N) E) (g : GL (Fin n) K) (Λ : Submodule (𝓞 E) (Fin N → E)) (Λ' : Submodule (𝓞 E) (Fin n → E)), HEq Λ' Λ → locSp W ρ Λ = colSpan W ((LinearMap.toMatrix' (stdCo σ J).toLinearMap * B.1).map ρ * (castGL h K g : Matrix (Fin N) (Fin N) K)) → locSp W ρ Λ' = (colSpan W (g : Matrix (Fin n) (Fin n) K)).map (((((LinearMap.toMatrix' (stdCo σ (J.reindex (finCongr h.symm) (finCongr h.symm))).toLinearMap * (Formalism.L2.PairingIndexBounds.F.reGL (finCongr h.symm) B).1).map ρ).submatrix (finCongr (rfl : n = n)) (finCongr (rfl : n = n))).mulVecLin).restrictScalars W) := by sorry
