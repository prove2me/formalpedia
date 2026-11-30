-- Prove2me | Theorems.hex_89.hex_78.Thm_GlobalTheory_NewPrime_FormNonzero_repOn_scalar
-- name    : GlobalTheory.NewPrime.FormNonzero.repOn_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:47.780714+00:00
-- url     : https://prove2.me/theorems/8978f60f-8f42-59c1-84f1-81c84ccea8f0
-- title:
--   Form Nonzero: rep On scalar
-- statement:
--   The Form Nonzero construction uses the rep On scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmallSubgroupCocycleFormNeZero.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmallSubgroupCocycleFormNeZero.lean#L26-L37

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_7a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulCocycleValuesZeroOnSmallSubgroupStatement
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_9d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallSubgroupCocycleFormNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.FormNonzero

theorem GlobalTheory.NewPrime.FormNonzero.repOn_scalar {G O Λ : Type} [Group G] [CommRing O] [CommRing Λ] [Algebra O Λ] {r : ℕ} (ρ : G →* GL (Fin r) O)
    (κ : G →* Λˣ) (Y : Type) [AddCommGroup Y] [Module Λ Y] (z : G) (d : O) (hκ : κ z = 1)
    (hz : (ρ z : Matrix (Fin r) (Fin r) O) = d • (1 : Matrix (Fin r) (Fin r) O)) (m : Fin r → Y) :
    repOn ρ κ Y z m = algebraMap O Λ d • m := by sorry
