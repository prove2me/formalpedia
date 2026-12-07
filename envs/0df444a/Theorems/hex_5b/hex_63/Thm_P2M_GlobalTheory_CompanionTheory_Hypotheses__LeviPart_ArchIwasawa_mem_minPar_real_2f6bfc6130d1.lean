-- Prove2me | Theorems.hex_5b.hex_63.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_mem_minPar_real_2f6bfc6130d1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_mem_minPar_real_2f6bfc6130d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:00.789685+00:00
-- url     : https://prove2.me/theorems/5b63a318-7e94-50be-9e95-cfdd892de915
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa mem min Par real 2f6bfc6130d1: P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa mem min Par real 2f6bfc6130
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa mem min Par real 2f6bfc6130d1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa mem min Par real 2f6bfc6130d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L164-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L164-L179

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecomp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ComplexOrder
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.ArchIwasawa
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_mem_minPar_real_2f6bfc6130d1 (hθ : IsInfFam θ) {r : ℕ} {X : Matrix (Fin V.rank) (Fin r) D.host.E}
    {Q : Matrix (Fin r) (Fin V.rank) D.host.E} (hQ : Q * X = 1) {p : GA D V} (hp : p ∈ GinfC V)
    (h : ∀ ρ, ∃ B : Matrix (Fin r) (Fin r) ℂ, B.BlockTriangular id ∧
      infMat D.sp.cm.sig V.gram (θ ρ) p * X.map (tauE D ρ) = X.map (tauE D ρ) * B) :
    p ∈ PositivityTheory.ThKR.minPar D.sp.cm.sig V.gram X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«ArchIwasawa».«mem_minPar_real» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_mem_minPar_real_2f6bfc6130d1
