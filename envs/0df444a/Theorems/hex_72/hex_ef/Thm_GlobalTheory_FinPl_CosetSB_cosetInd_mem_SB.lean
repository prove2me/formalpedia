-- Prove2me | Theorems.hex_72.hex_ef.Thm_GlobalTheory_FinPl_CosetSB_cosetInd_mem_SB
-- name    : GlobalTheory.FinPl.CosetSB.cosetInd_mem_SB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:10:00.69848+00:00
-- url     : https://prove2.me/theorems/72ef3f53-91a6-560a-8039-e6feb3247a59
-- title:
--   Coset SB: coset Ind mem SB
-- statement:
--   The Coset SB construction uses the coset Ind mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DualLatticeCosetIndicatorIsSchwartzBruhat.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DualLatticeCosetIndicatorIsSchwartzBruhat.lean#L11-L31

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_11.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicator
import Definitions.hex_b9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.CosetSB

theorem GlobalTheory.FinPl.CosetSB.cosetInd_mem_SB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : Type) [Fintype n] [DecidableEq n] (q : Unif k) (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k]
    (f : Module.Dual 𝓀[k] (Red L)), cosetInd q L f ∈ SB (n → k) := by sorry
