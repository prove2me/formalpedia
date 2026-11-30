-- Prove2me | Theorems.hex_ae.hex_ef.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_lidx_congr
-- name    : Formalism.BasicNotions.SkeletonIndexLemmas.lidx_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:48.125571+00:00
-- url     : https://prove2.me/theorems/aeef73e7-5b8f-558e-b459-285babb14416
-- title:
--   Skeleton Index Lemmas: lidx congr
-- statement:
--   The Skeleton Index Lemmas construction uses the lidx congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L313-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L313-L320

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

theorem Formalism.BasicNotions.SkeletonIndexLemmas.lidx_congr (w : HeightOneSpectrum (𝓞 K)) {A A' B B' : Submodule (𝓞 K) V}
    (hA : localization₂ w.asIdeal A = localization₂ w.asIdeal A') (hB : localization₂ w.asIdeal B = localization₂ w.asIdeal B') :
    lidx w.asIdeal A B = lidx w.asIdeal A' B' := by sorry
