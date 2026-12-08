-- Prove2me | Theorems.hex_74.hex_e7.Thm_GlobalTheory_OtherPlace_pr_placeIdem_other
-- name    : GlobalTheory.OtherPlace.pr_placeIdem_other
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:23:53.952359+00:00
-- url     : https://prove2.me/theorems/74e7793f-f184-5ffe-b876-49de6dafc994
-- title:
--   Other Place: pr place Idem other
-- statement:
--   The Other Place construction uses the pr place Idem other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixProjEqOneOfSuppAtDistinctFinitePlace.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixProjEqOneOfSuppAtDistinctFinitePlace.lean#L13-L25

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
import Definitions.hex_0a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixProjEqOneOfSuppAtDistinctFinitePlace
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OtherPlace

theorem GlobalTheory.OtherPlace.pr_placeIdem_other {D : D7} {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']
    (q : GlobalTheory.FinPl.SplitPt D k) (q' : GlobalTheory.FinPl.SplitPt D k') (hv : q.v ≠ q'.v) :
    q.pr (q'.e + cA D q'.e) = 0 := by sorry
