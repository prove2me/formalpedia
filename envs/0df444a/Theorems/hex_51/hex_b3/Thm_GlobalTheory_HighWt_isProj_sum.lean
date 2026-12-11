-- Prove2me | Theorems.hex_51.hex_b3.Thm_GlobalTheory_HighWt_isProj_sum
-- name    : GlobalTheory.HighWt.isProj_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:15:24.142065+00:00
-- url     : https://prove2.me/theorems/51b3f5fe-b05c-56d6-bd10-48e3fc9e2b38
-- title:
--   High Wt: is Proj sum
-- statement:
--   The High Wt construction uses the is Proj sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointRowWeightDualWeylModule.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointRowWeightDualWeylModule.lean#L91-L108

import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_08.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointRowWeightDualWeylModule
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.HighWt
variable (O : Type) [CommRing O] (N : ℕ) {ι : Type} [DecidableEq ι] (lam : ι → ℕ → ℕ)
variable {O N lam}

theorem GlobalTheory.HighWt.isProj_sum (τ : ι) (e : (Fin N → ℕ) → Module.End O (NablaT O N lam)) (he : ∀ w, IsProj O N lam τ w (e w)) :
    ∑ w ∈ wtBox N lam τ, e w = 1 := by sorry
