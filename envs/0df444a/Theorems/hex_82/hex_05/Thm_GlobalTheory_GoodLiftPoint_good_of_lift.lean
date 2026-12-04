-- Prove2me | Theorems.hex_82.hex_05.Thm_GlobalTheory_GoodLiftPoint_good_of_lift
-- name    : GlobalTheory.GoodLiftPoint.good_of_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:11:02.531934+00:00
-- url     : https://prove2.me/theorems/8205c84e-8f22-5203-88fa-90d969cf5f84
-- title:
--   Good Lift Point: good of lift
-- statement:
--   The Good Lift Point construction uses the good of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftGoodRowPointGood.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftGoodRowPointGood.lean#L12-L26

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_80.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabCompat
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AtMOfParamRec
import Definitions.hex_b0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGoodRowPointGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.GoodLiftPoint

theorem GlobalTheory.GoodLiftPoint.good_of_lift : ∀ (D : D7), SumRepresentations.Conclusion42 D → ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (P : D.naut.AV i) (x : D.nd.X i), D.nd.goodRow σ → thetaOf D.nd D.naut i σ P → D.naut.ptV i P = some x → x ∈ ZgoodN D.nd D.naut i ∧ AtM D.nd D.naut i σ := by sorry
