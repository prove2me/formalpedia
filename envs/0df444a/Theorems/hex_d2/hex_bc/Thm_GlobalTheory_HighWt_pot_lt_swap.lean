-- Prove2me | Theorems.hex_d2.hex_bc.Thm_GlobalTheory_HighWt_pot_lt_swap
-- name    : GlobalTheory.HighWt.pot_lt_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:47:30.543225+00:00
-- url     : https://prove2.me/theorems/d2bca577-a796-5c31-aa69-ebf5d3b59013
-- title:
--   High Wt: pot lt swap
-- statement:
--   The High Wt construction uses the pot lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightAntitoneOfMaxPotential.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightAntitoneOfMaxPotential.lean#L182-L192

import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial
open GlobalTheory GlobalTheory.HighWt

theorem GlobalTheory.HighWt.pot_lt_swap {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Fin N → ℕ) (τ : ι) (a b : Fin N)
    (hab : (b : ℕ) = a + 1) (h : w τ a < w τ b) : pot N w < pot N (Function.update w τ (w τ ∘ Equiv.swap a b)) := by sorry
