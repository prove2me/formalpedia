-- Prove2me | Theorems.hex_d1.hex_70.Thm_GlobalTheory_FinPl_LineAct_ColTrans_map_pr_rat
-- name    : GlobalTheory.FinPl.LineAct.ColTrans.map_pr_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:45:37.114037+00:00
-- url     : https://prove2.me/theorems/d170726e-af59-5628-8a28-455deebb63dc
-- title:
--   Col Trans: map pr rat
-- statement:
--   The Col Trans construction uses the map pr rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KappaConjugateHalfPointTranslatesLastColumn.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KappaConjugateHalfPointTranslatesLastColumn.lean#L28-L30

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualPickDot
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
import Definitions.hex_d8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaConjugateHalfPointTranslatesLastColumn
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LineAct GlobalTheory.FinPl.LineAct.ColTrans
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FinPl.LineAct.ColTrans.map_pr_rat (p : SplitPt D k) {m n : ℕ} (M : Matrix (Fin m) (Fin n) D.host.E) :
    (rat M : Mx D m n).map p.pr = M.map (iota p) := by sorry
