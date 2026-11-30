-- Prove2me | Theorems.hex_9e.hex_e7.Thm_GlobalTheory_TamCnt_LocLift_secM_sub_one_mulVec
-- name    : GlobalTheory.TamCnt.LocLift.secM_sub_one_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:53.976273+00:00
-- url     : https://prove2.me/theorems/9ee7cab1-3ef2-5831-b7ba-c26c48fb86a2
-- title:
--   Loc Lift: sec M sub one mul Vec
-- statement:
--   The Loc Lift construction uses the sec M sub one mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L75-L81

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_98.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.LocLift
open MassDataLevelSSteps.EvalVW MassDataLevelSSteps.EvalVSpec
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {j : R' →ₗ[F] R} {n : ℕ}

theorem GlobalTheory.TamCnt.LocLift.secM_sub_one_mulVec (hj : ∀ x y, j (x * y) = j x * j y) (φ : R →ₐ[F] R')
    (hφ : ∀ x y, j x * y = j (x * φ y)) (A : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) (y : Fin n → R ⊗[F] E) :
    (secM j A - 1) *ᵥ y =
      fun a => Jt j (((A - 1) *ᵥ fun b => Algebra.TensorProduct.map φ (AlgHom.id F E) (y b)) a) := by sorry
