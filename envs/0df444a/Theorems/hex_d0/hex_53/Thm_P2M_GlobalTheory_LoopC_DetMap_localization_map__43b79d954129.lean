-- Prove2me | Theorems.hex_d0.hex_53.Thm_P2M_GlobalTheory_LoopC_DetMap_localization_map__43b79d954129
-- name    : P2M_GlobalTheory_LoopC_DetMap_localization_map__43b79d954129
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:18.558653+00:00
-- url     : https://prove2.me/theorems/d053ef05-8fb8-50d3-ab84-b77680695272
-- title:
--   P2 M Global Theory Loop C Det Map localization map  43b79d954129: P2 M Global Theory Loop C Det Map localization map  43b79d954129
-- statement:
--   The P2 M Global Theory Loop C Det Map localization map  43b79d954129 construction uses the P2 M Global Theory Loop C Det Map localization map  43b79d954129 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatDetHMapInjectiveIsometry.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatDetHMapInjectiveIsometry.lean#L33-L51

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_89.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatDetHMapInjectiveIsometry
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.DetMap
variable {R K U V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup U] [Module K U] [Module R U] [IsScalarTower R K U]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

theorem P2M_GlobalTheory_LoopC_DetMap_localization_map__43b79d954129 (hRK : Function.Injective (algebraMap R K)) (i : U →ₗ[K] V)
    (hi : Function.Injective i) (p : Ideal R) [p.IsPrime] (A : Submodule R U) :
    Formalism.HermitianLatticesTheory.localization₂ p (A.map (i.restrictScalars R)) = (Formalism.HermitianLatticesTheory.localization₂ p A).map (i.restrictScalars R) := by sorry

alias «GlobalTheory».«LoopC».«DetMap».«localization_map₂» := P2M_GlobalTheory_LoopC_DetMap_localization_map__43b79d954129
