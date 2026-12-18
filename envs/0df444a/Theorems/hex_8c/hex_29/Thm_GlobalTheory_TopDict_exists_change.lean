-- Prove2me | Theorems.hex_8c.hex_29.Thm_GlobalTheory_TopDict_exists_change
-- name    : GlobalTheory.TopDict.exists_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:36:17.894656+00:00
-- url     : https://prove2.me/theorems/8c29f2f7-210f-5d64-a520-0b6499062614
-- title:
--   Top Dict: exists change
-- statement:
--   The Top Dict construction uses the exists change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L110-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L110-L166

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_17.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstIsFinFFrames
import Definitions.hex_87.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinFSndFrames
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorMaximalCompactMovedBases
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExists
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f3.hex_a4.Thm_GlobalTheory_VolHeckeCompare_exists_change
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopDict
open Matrix
open GlobalTheory.FockSubst GlobalTheory.FockCompare GlobalTheory.OrientedHeis

theorem GlobalTheory.TopDict.exists_change {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (S T : HSp D) (hψ : IsStdChar D ψ (-1))
    (hθ : IsInfFam θ) (sS B₁ B₂ : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (sT C₁ C₂ : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (hS : ∀ ρ, IsCartanInv (gramAt D S ρ) (sS ρ)) (hT : ∀ ρ, IsCartanInv (gramAt D T ρ) (sT ρ))
    (h₁ : ∀ ρ, ∃ e, IsEigB (sS ρ) (B₁ ρ) e) (h₂ : ∀ ρ, ∃ e, IsEigB (sS ρ) (B₂ ρ) e)
    (k₁ : ∀ ρ, ∃ e, IsEigB (sT ρ) (C₁ ρ) e) (k₂ : ∀ ρ, ∃ e, IsEigB (sT ρ) (C₂ ρ) e) :
    ∃ σ : PolF D T.rank S.rank ≃ₗ[ℂ] PolF D T.rank S.rank, ∀ f, IsThetaFunO ψ S T f → ∀ P,
      pureTensorO ψ θ S T sS sT B₂ C₂ f P = pureTensorO ψ θ S T sS sT B₁ C₁ f (σ P) := by sorry
