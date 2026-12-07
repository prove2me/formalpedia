-- Prove2me | Theorems.hex_ce.hex_51.Thm_GlobalTheory_MixPer_Decomp_exists_B
-- name    : GlobalTheory.MixPer.Decomp.exists_B
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:49:41.17664+00:00
-- url     : https://prove2.me/theorems/ce51aca6-f69a-5b2c-939a-af2cb716fbd4
-- title:
--   Decomp: exists B
-- statement:
--   The Decomp construction uses the exists B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L71-L85

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem GlobalTheory.MixPer.Decomp.exists_B {n : GA D S}
    (h2 : ∀ y, (GlobalTheory.BesselChar.perpMat S d.e).map (incA D) *ᵥ y = 0 →
      ∃ a, mt S n *ᵥ y = y + d.e.map (incA D) *ᵥ a) :
    ∃ B : Mx D ρ S₀.rank, mt S n ⬝ d.j0 = d.j0 + d.jX ⬝ B := by sorry
