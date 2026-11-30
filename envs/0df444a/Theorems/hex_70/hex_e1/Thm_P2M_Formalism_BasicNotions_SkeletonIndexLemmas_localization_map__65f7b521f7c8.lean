-- Prove2me | Theorems.hex_70.hex_e1.Thm_P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8
-- name    : P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:05:32.389536+00:00
-- url     : https://prove2.me/theorems/70e1900a-3bbf-4617-9046-c7532dfc5820
-- title:
--   P2 M Formalism Basic Notions Skeleton Index Lemmas localization map  65f7b521f7c8: P2 M Formalism Basic Notions Skeleton Index Lemmas localization map  65f7b521f7c8
-- statement:
--   The P2 M Formalism Basic Notions Skeleton Index Lemmas localization map  65f7b521f7c8 construction uses the P2 M Formalism Basic Notions Skeleton Index Lemmas localization map  65f7b521f7c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L322-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L322-L338

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8 (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V') (L : Submodule (𝓞 K) V) :
    localization₂ w.asIdeal (L.map (f.restrictScalars (𝓞 K))) = (localization₂ w.asIdeal L).map (f.restrictScalars (𝓞 K)) := by sorry

alias «Formalism».«BasicNotions».«SkeletonIndexLemmas».«localization_map₂» := P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8
