-- Prove2me | Theorems.hex_48.hex_c5.Thm_PositivityTheory_KB_MeanLatticeAction_mean_inv
-- name    : PositivityTheory.KB.MeanLatticeAction.mean_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:36.905125+00:00
-- url     : https://prove2.me/theorems/48c59036-9453-5fee-ae40-c8a3ee5033ae
-- title:
--   Mean Lattice Action: mean inv
-- statement:
--   The Mean Lattice Action construction uses the mean inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MeanLatticeCounts/CountableLatS.lean#L124-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MeanLatticeCounts/CountableLatS.lean#L124-L151

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.MeanLatticeAction.mean_inv (hN : 1 ≤ N) (d : Dom L N) {q : ℕ} (ω : Form (HS L N) q)
    (hγ : ∀ γ, FInv ω (emb L N γ)) (hs : ∀ s, FInv ω (scal L N s))
    (hi : IntegrableOn (fun x => fr ω (ofS L N x)) d.D d.μ) {u : Gp L N}
    (hu : actL u (one L N).1 = (one L N).1) :
    (∫ y in d.D, fr ω (ofS L N y) ∂d.μ).compContinuousLinearMap (actL u) =
      ∫ y in d.D, fr ω (ofS L N y) ∂d.μ := by sorry
