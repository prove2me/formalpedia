-- Prove2me | Theorems.hex_d0.hex_59.Thm_P2M_GlobalTheory_DualEmb_lie_part__76d1a1b041aa
-- name    : P2M_GlobalTheory_DualEmb_lie_part__76d1a1b041aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:17.933907+00:00
-- url     : https://prove2.me/theorems/d059bdeb-f087-51e7-a334-8d70579d8b56
-- title:
--   P2 M Global Theory Dual Emb lie part  76d1a1b041aa: P2 M Global Theory Dual Emb lie part  76d1a1b041aa
-- statement:
--   The P2 M Global Theory Dual Emb lie part  76d1a1b041aa construction uses the P2 M Global Theory Dual Emb lie part  76d1a1b041aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCapelliIntertwine.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCapelliIntertwine.lean#L47-L58

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_6f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCapelliIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DualEmb
open PI.UpqRep GlobalTheory.DerivedAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_GlobalTheory_DualEmb_lie_part__76d1a1b041aa (Y : Mx k r) :
    InLieHpk k r ((1 / (2 * Complex.I)) • (Y - -(Formalism.QuantumDeterminants.Hpk k r * Yᴴ * Formalism.QuantumDeterminants.Hpk k r))) := by sorry

alias «GlobalTheory».«DualEmb».«lie_part₂» := P2M_GlobalTheory_DualEmb_lie_part__76d1a1b041aa
