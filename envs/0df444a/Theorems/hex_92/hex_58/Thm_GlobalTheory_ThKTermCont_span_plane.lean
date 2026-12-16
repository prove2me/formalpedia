-- Prove2me | Theorems.hex_92.hex_58.Thm_GlobalTheory_ThKTermCont_span_plane
-- name    : GlobalTheory.ThKTermCont.span_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:15:11.086589+00:00
-- url     : https://prove2.me/theorems/92589653-fa2f-579b-8e00-773b4f425c4b
-- title:
--   Th KTerm Cont: span plane
-- statement:
--   The Th KTerm Cont construction uses the span plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSixth.lean#L42-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSixth.lean#L42-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerComposition
import Definitions.hex_4b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseASecond
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentThirteenthStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSixth
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKTermCont

theorem GlobalTheory.ThKTermCont.span_plane {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) {n d₂ : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : ∀ i j, σ (J j i) = J i j) (H : Plane E n d₂)
    (hn : d₂ + 2 = n) (hxx : form σ J H.x H.x = 0) (hyy : form σ J H.y H.y = 0) (hxy : form σ J H.x H.y = 1)
    (horth : ∀ u, form σ J (H.ι *ᵥ u) H.x = 0 ∧ form σ J (H.ι *ᵥ u) H.y = 0) (hinj : Function.Injective H.ι.mulVec) :
    ∀ v : Fin n → E, ∃ (s t : E) (u : Fin d₂ → E), v = s • H.x + H.ι *ᵥ u + t • H.y := by sorry
