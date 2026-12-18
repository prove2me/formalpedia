-- Prove2me | Theorems.hex_9d.hex_75.Thm_GlobalTheory_AnnPiece_ann_open
-- name    : GlobalTheory.AnnPiece.ann_open
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:43:18.949867+00:00
-- url     : https://prove2.me/theorems/9d75f071-ecb1-5633-8239-0f0fab874809
-- title:
--   Ann Piece: ann open
-- statement:
--   The Ann Piece construction uses the ann open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiAnnihilatorPieceCompactOpen.lean#L135-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiAnnihilatorPieceCompactOpen.lean#L135-L166

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_a4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulSelfDualHomLatticeMemDepthLatticeStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NsmulProjectionXColumnsMemSelfDualLatticeStatement
import Definitions.hex_c0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualModulusShiftHomLatticeOwnAnnihilatorStatement
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiAnnihilatorPieceCompactOpen
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AnnPiece
variable {D : D7}
variable {V V₀ W : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) (ψ : AddChar (AF D.host.F) ℂ) (Γ : AddSubgroup (WO V W))
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem GlobalTheory.AnnPiece.ann_open (hψ : Continuous ψ) (hψ1 : ∀ x, ‖ψ x‖ = 1) (C : Set (Mx D W.rank ρ)) (hC : IsCompact C)
    (hΓC : ∀ a, dV.extX W a ∈ Γ → a ∈ C) :
    ∃ U : Set (Mx D W.rank ρ), IsOpen U ∧ (0 : Mx D W.rank ρ) ∈ U ∧ ∀ a' ∈ U, MxAt (fun _ => True) a' → a' ∈ ann dV ψ Γ := by sorry
