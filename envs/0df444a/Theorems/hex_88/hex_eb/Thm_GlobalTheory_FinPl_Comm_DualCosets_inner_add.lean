-- Prove2me | Theorems.hex_88.hex_eb.Thm_GlobalTheory_FinPl_Comm_DualCosets_inner_add
-- name    : GlobalTheory.FinPl.Comm.DualCosets.inner_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:28:14.302987+00:00
-- url     : https://prove2.me/theorems/88eb1679-cc30-5eab-b131-15ec679645d9
-- title:
--   Dual Cosets: inner add
-- statement:
--   The Dual Cosets construction uses the inner add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingCharIndicatorDualLatticeCosets.lean#L142-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingCharIndicatorDualLatticeCosets.lean#L142-L155

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_bd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosets
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum InDual Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm GlobalTheory.FinPl.Comm.DualCosets
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.FinPl.Comm.DualCosets.inner_add (χ : AddChar k Circle) (hχ : HasConductor χ 1) {e : k} (he : e = 1 ∨ e = -1)
    [MeasurableSpace k] (μ : Measure (n → k)) (L : Submodule 𝒪[k] (n → k)) {a : (n → k) → ℂ}
    (ha : ∀ y, y ∉ L → a y = 0) (η ξ : n → k) (hξ : InDual L ξ) :
    ∫ y, a y * (χ (e * ((η + ξ) ⬝ᵥ y)) : ℂ) ∂μ = ∫ y, a y * (χ (e * (η ⬝ᵥ y)) : ℂ) ∂μ := by sorry
