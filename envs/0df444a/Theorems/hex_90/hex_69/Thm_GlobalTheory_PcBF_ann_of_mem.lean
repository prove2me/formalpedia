-- Prove2me | Theorems.hex_90.hex_69.Thm_GlobalTheory_PcBF_ann_of_mem
-- name    : GlobalTheory.PcBF.ann_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:50:54.100047+00:00
-- url     : https://prove2.me/theorems/9069df40-f19f-5013-9e02-bf325b96f155
-- title:
--   Pc BF: ann of mem
-- statement:
--   The Pc BF construction uses the ann of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L35-L44

import Mathlib
import Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLatticeStandardParabolicStatement
import Definitions.hex_47.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiAnnihilatorPieceCompactOpenStatement
import Definitions.hex_e6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBFiniteAdelicLatticesStatement
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BidualityDepthLatticePieceBesselStepStatement
import Definitions.hex_2e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBMutualAnnihilatorsStatement
import Definitions.hex_d4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialBesselStepUnitriangularStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCorePieceFiniteNonzeroVacuumStatement
import Definitions.hex_28.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ec.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissible
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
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
open GlobalTheory GlobalTheory.PcBF
variable {D : D7}

theorem GlobalTheory.PcBF.ann_of_mem {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
    (ψ : AddChar (AF D.host.F) ℂ) (Γ Γ' : AddSubgroup (WO V W)) {a' : Mx D W.rank ρ}
    (ha' : a' ∈ (piecesOf (W₀ := W₀) dV dW ψ Γ Γ').A₂) :
    ∀ a ∈ (piecesOf (W₀ := W₀) dV dW ψ Γ Γ').A₁, ψ (symplO V W (dV.extX W a) (dV.extY W a')) = 1 := by sorry
