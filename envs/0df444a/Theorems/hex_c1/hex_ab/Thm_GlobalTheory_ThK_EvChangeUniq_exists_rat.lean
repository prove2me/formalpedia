-- Prove2me | Theorems.hex_c1.hex_ab.Thm_GlobalTheory_ThK_EvChangeUniq_exists_rat
-- name    : GlobalTheory.ThK.EvChangeUniq.exists_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:37:19.290655+00:00
-- url     : https://prove2.me/theorems/c1ab963c-65a0-5c74-a327-93aa3807c5a1
-- title:
--   Ev Change Uniq: exists rat
-- statement:
--   The Ev Change Uniq construction uses the exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L30-L41

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_b5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalsLagrangian
import Definitions.hex_86.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_FinWeil_AdelicChar_exists_rat
import Theorems.hex_26.hex_c0.Thm_GlobalTheory_NormSign_exists_rat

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvChangeUniq

theorem GlobalTheory.ThK.EvChangeUniq.exists_rat {F R κ V : Type} [Field F] [CommRing R] [Algebra F R] [AddCommGroup V] [Module F V]
    (h : Function.Injective (algebraMap F R)) (c : V →ₗ[F] ((κ → R) × (κ → R)))
    (hc : ∀ x, ∃ w, c x = ratInc F R κ w) :
    ∃ q : V →ₗ[F] ((κ → F) × (κ → F)), ∀ x, ratInc F R κ (q x) = c x := by sorry
