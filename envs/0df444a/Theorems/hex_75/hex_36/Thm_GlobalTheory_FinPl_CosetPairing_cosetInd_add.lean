-- Prove2me | Theorems.hex_75.hex_36.Thm_GlobalTheory_FinPl_CosetPairing_cosetInd_add
-- name    : GlobalTheory.FinPl.CosetPairing.cosetInd_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:41:41.39867+00:00
-- url     : https://prove2.me/theorems/7536ca27-207d-5235-bf87-4ad03932a600
-- title:
--   Coset Pairing: coset Ind add
-- statement:
--   The Coset Pairing construction uses the coset Ind add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingPairCharIndicatorCosetIndicator.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingPairCharIndicatorCosetIndicator.lean#L42-L48

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_11.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicator
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum Lifts InDual)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.CosetPairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n]

theorem GlobalTheory.FinPl.CosetPairing.cosetInd_add (q : Unif k) {L : Submodule 𝒪[k] (n → k)} {f : Module.Dual 𝓀[k] (Red L)} {F : n → k}
    (hF : Lifts L F f) (η : n → k) : cosetInd q L f (η + q.inv • F) = dualInd L η := by sorry
