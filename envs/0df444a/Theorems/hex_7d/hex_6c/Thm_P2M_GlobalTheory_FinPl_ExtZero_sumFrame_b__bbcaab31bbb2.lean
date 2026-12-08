-- Prove2me | Theorems.hex_7d.hex_6c.Thm_P2M_GlobalTheory_FinPl_ExtZero_sumFrame_b__bbcaab31bbb2
-- name    : P2M_GlobalTheory_FinPl_ExtZero_sumFrame_b__bbcaab31bbb2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:32:40.332759+00:00
-- url     : https://prove2.me/theorems/7d6c304b-0663-5bad-8449-f86ebc3006d2
-- title:
--   P2 M Global Theory Fin Pl Ext Zero sum Frame b  bbcaab31bbb2: P2 M Global Theory Fin Pl Ext Zero sum Frame b  bbcaab31bbb2
-- statement:
--   The P2 M Global Theory Fin Pl Ext Zero sum Frame b  bbcaab31bbb2 construction uses the P2 M Global Theory Fin Pl Ext Zero sum Frame b  bbcaab31bbb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroTargetTensorRowProduct.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroTargetTensorRowProduct.lean#L37-L79

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_68.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroTargetTensorRowProduct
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtZero
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {p : SplitPt D k}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem P2M_GlobalTheory_FinPl_ExtZero_sumFrame_b__bbcaab31bbb2 {S A L : HSp D} (o : OrthDec S A L) (ζ : Fin L.rank → D.host.E) (hζ : IsLineVec L ζ)
    (α : Frame p A n') (α₀ : Frame p S (n' ⊕ Fin 1)) (hs : IsSumFrame o ζ α α₀) :
    α₀.b' = fromRows (α.b' * o.pA.map p.pr)
      (replicateRow (Fin 1) ((p.pr (incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ)))⁻¹ •
        ((fun j => p.pr (incA D ((star ζ ᵥ* L.gram) j))) ᵥ* o.pB.map p.pr))) := by sorry

alias «GlobalTheory».«FinPl».«ExtZero».«sumFrame_b'» := P2M_GlobalTheory_FinPl_ExtZero_sumFrame_b__bbcaab31bbb2
