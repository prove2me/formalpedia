-- Prove2me | Theorems.hex_70.hex_73.Thm_PositivityTheory_SiegelWeilFormula_Tpar_frame_xy
-- name    : PositivityTheory.SiegelWeilFormula.Tpar.frame_xy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:44.5902+00:00
-- url     : https://prove2.me/theorems/70739262-bc58-5602-bdb3-c3a43e130e7a
-- title:
--   Tpar: frame xy
-- statement:
--   The Tpar construction uses the frame xy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L49-L54

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_46.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_InvMulSelfMatrixDoubled
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Tpar.frame_xy {b : GL (Fin n ⊕ Fin n) E} (h : IsFrame2 σ Y b) :
    b.1.toCols₁ᵀ * dbl Y.J * b.1.toCols₂.map σ = 1 := by sorry
