-- Prove2me | Theorems.hex_79.hex_d6.Thm_GlobalTheory_FinPl_Comm_fpair_charInd_dualInd
-- name    : GlobalTheory.FinPl.Comm.fpair_charInd_dualInd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:42:12.063049+00:00
-- url     : https://prove2.me/theorems/79d6b0ea-bcdf-55ff-b825-b9bc7b6d9c51
-- title:
--   Comm: fpair char Ind dual Ind
-- statement:
--   The Comm construction uses the fpair char Ind dual Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingPairCharIndicatorDualLatticeIndica.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingPairCharIndicatorDualLatticeIndica.lean#L11-L59

import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_e4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndica
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum)
open GlobalTheory.FinPl.Comm (fpair)
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm

theorem GlobalTheory.FinPl.Comm.fpair_charInd_dualInd : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : Type) [Fintype n] [DecidableEq n]
    (q : Unif k) (χ : AddChar k Circle) (hχ : HasConductor χ 1) (e : k), (e = 1 ∨ e = -1) →
    ∀ (μ : Measure (n → k)) [μ.IsAddHaarMeasure] (Q : Pair k n),
      fpair χ e μ (charInd (resChar χ hχ q) Q) (dualInd Q.lat) = 0 := by sorry
