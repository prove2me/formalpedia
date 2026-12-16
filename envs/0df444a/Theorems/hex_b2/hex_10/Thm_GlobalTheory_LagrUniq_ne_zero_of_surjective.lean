-- Prove2me | Theorems.hex_b2.hex_10.Thm_GlobalTheory_LagrUniq_ne_zero_of_surjective
-- name    : GlobalTheory.LagrUniq.ne_zero_of_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T06:38:54.851453+00:00
-- url     : https://prove2.me/theorems/b2104689-48f6-5fad-85b1-d1d259641b1b
-- title:
--   Lagr Uniq: ne zero of surjective
-- statement:
--   The Lagr Uniq construction uses the ne zero of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneFactor.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneFactor.lean#L79-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_79.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitiveStatement
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitianStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneFactor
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
open GlobalTheory GlobalTheory.LagrUniq
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LagrUniq.ne_zero_of_surjective {κ : Type} [Fintype κ] {ei : SInf F κ →L[ℂ] SInf F κ} (h : Function.Surjective ei) :
    ei ≠ 0 := by sorry
