-- Prove2me | Theorems.hex_c1.hex_54.Thm_GlobalTheory_FacSmall_ctf_om
-- name    : GlobalTheory.FacSmall.ctf_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:40:38.458419+00:00
-- url     : https://prove2.me/theorems/c154ed58-5972-565b-b8eb-602a2f518c35
-- title:
--   Fac Small: ctf om
-- statement:
--   The Fac Small construction uses the ctf om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentThetaPeriod.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentThetaPeriod.lean#L43-L49

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegralStatement
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegralTwo
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationAwayBaseStatement
import Definitions.hex_bf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationBasePlaceStatement
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUniqueStatement
import Definitions.hex_46.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSchwartzStableUnderW
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugAtStableWUnitaryStatement
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriod
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FacSmall

theorem GlobalTheory.FacSmall.ctf_om {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} (H' : Plane E d d₁) (μ : Measure (unip σ W H'))
    (𝓕 : Set (unip σ W H')) (M : Model σ X W) (om : Rep σ X W) (Ψ : (Fin n × Fin d → AF F) → ℂ) (k h : UA σ W.J) :
    GlobalTheory.CtTyp.ctf H' μ 𝓕 (M.I om (om (1, k) Ψ)) h = GlobalTheory.CtTyp.ctf H' μ 𝓕 (M.I om Ψ) (h * k) := by sorry
