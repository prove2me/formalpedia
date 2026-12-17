-- Prove2me | Theorems.hex_63.hex_dc.Thm_P2M_GlobalTheory_Core_Mi_LatMatch_colProj_mulVec__c025cd9da8be
-- name    : P2M_GlobalTheory_Core_Mi_LatMatch_colProj_mulVec__c025cd9da8be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:06:38.798596+00:00
-- url     : https://prove2.me/theorems/63dc1fd4-340a-56cc-98d0-5b2d0c6f1272
-- title:
--   P2 M Global Theory Core Mi Lat Match col Proj mul Vec  c025cd9da8be: P2 M Global Theory Core Mi Lat Match col Proj mul Vec  c025cd9da8be
-- statement:
--   The P2 M Global Theory Core Mi Lat Match col Proj mul Vec  c025cd9da8be construction uses the P2 M Global Theory Core Mi Lat Match col Proj mul Vec  c025cd9da8be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLineStableLatticeSplitsAlongWittSelfDual.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLineStableLatticeSplitsAlongWittSelfDual.lean#L37-L42

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_31.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLineStableLatticeSplitsAlongWittSelfDual
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch
open GlobalTheory.SeeSaw.SplitLat
variable {D : D7}

theorem P2M_GlobalTheory_Core_Mi_LatMatch_colProj_mulVec__c025cd9da8be {S : HSp D} {ρ m : ℕ} (q : Matrix (Fin ρ) (Fin m) D.host.E)
    (f : Matrix (Fin S.rank) (Fin ρ) D.host.E) (i : Fin ρ) (x : Fin m → D.host.E) :
    colProj q f i *ᵥ x = fun r => (q *ᵥ x) i * f r i := by sorry

alias «GlobalTheory».«Core».«Mi».«LatMatch».«colProj_mulVec'» := P2M_GlobalTheory_Core_Mi_LatMatch_colProj_mulVec__c025cd9da8be
