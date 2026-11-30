-- Prove2me | Theorems.hex_64.hex_f5.Thm_P2M_GlobalTheory_DerivedAction_lie_conj__00df61d4eb1d
-- name    : P2M_GlobalTheory_DerivedAction_lie_conj__00df61d4eb1d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:08.899057+00:00
-- url     : https://prove2.me/theorems/64f5e2f6-bbb3-544c-a2d9-2943fa99dc2d
-- title:
--   P2 M Global Theory Derived Action lie conj  00df61d4eb1d: P2 M Global Theory Derived Action lie conj  00df61d4eb1d
-- statement:
--   The P2 M Global Theory Derived Action lie conj  00df61d4eb1d construction uses the P2 M Global Theory Derived Action lie conj  00df61d4eb1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivedActionDiscreteSeriesProperties.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivedActionDiscreteSeriesProperties.lean#L54-L58

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DerivedAction
open PI.UpqRep PI.UnitaryGroupMassFormula.CapelliEig
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_DerivedAction_lie_conj__00df61d4eb1d {X g : Mx k r} (hX : InLieHpk k r X) (hg : g ∈ UH (Hpk k r)) :
    InLieHpk k r (g * X * g⁻¹) := by sorry

alias «GlobalTheory».«DerivedAction».«lie_conj'» := P2M_GlobalTheory_DerivedAction_lie_conj__00df61d4eb1d
