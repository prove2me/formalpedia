-- Prove2me | Theorems.hex_8a.hex_16.Thm_GlobalTheory_TamCnt_LocLift_map_eq_Jt
-- name    : GlobalTheory.TamCnt.LocLift.map_eq_Jt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:55.53158+00:00
-- url     : https://prove2.me/theorems/8a1631bf-748f-5279-849b-0245f78b2a62
-- title:
--   Loc Lift: map eq Jt
-- statement:
--   The Loc Lift construction uses the map eq Jt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L93-L98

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

theorem GlobalTheory.TamCnt.LocLift.map_eq_Jt (φ : R →ₐ[F] R') (y : R ⊗[F] E) :
    Algebra.TensorProduct.map φ (AlgHom.id F E) y = Jt φ.toLinearMap y := by sorry
