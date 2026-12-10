-- Prove2me | Theorems.hex_75.hex_97.Thm_GlobalTheory_ExpFrame_Eigenform_quot_ker_stable
-- name    : GlobalTheory.ExpFrame.Eigenform.quot_ker_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:06:11.78256+00:00
-- url     : https://prove2.me/theorems/759731f6-9d5c-5fa4-91a1-1fb8aa814a9e
-- title:
--   Eigenform: quot ker stable
-- statement:
--   The Eigenform construction uses the quot ker stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharZeroEigenformSurvivingCompositionFacto.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharZeroEigenformSurvivingCompositionFacto.lean#L53-L61

import Mathlib
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_46.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHeckeEigensystemDeligneSerreStatement
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFiniteFrameLatticeFormsStatement
import Definitions.hex_46.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentFrameFormsBaseChangeStatement
import Definitions.hex_a8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsToLatticeOfFiniteInvertibleStabilisersStatement
import Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastFrameCoeffRingNotDvdStatement
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylEqBotOfNotAntitoneStatement
import Definitions.hex_ab.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharZeroEigenformSurvivingCompositionFacto
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open MvPolynomial
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Eigenform

theorem GlobalTheory.ExpFrame.Eigenform.quot_ker_stable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (F : Frame l ι N)
    (mu : ι → ℕ → ℕ) (jKm : F.K →* alg F.O N mu) (ϖ : F.O) (κ : F.K) (x : NablaT F.O N mu)
    (hx : x ∈ (Ideal.span {ϖ} • ⊤ : Submodule F.O (NablaT F.O N mu))) :
    repOf F.O (A := alg F.O N mu) jKm (NablaT F.O N mu) κ x ∈ (Ideal.span {ϖ} • ⊤ : Submodule F.O (NablaT F.O N mu)) := by sorry
