-- Prove2me | Theorems.hex_af.hex_91.Thm_Ysupp_exists_hasSupport
-- name    : Ysupp.exists_hasSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:21:42.649785+00:00
-- url     : https://prove2.me/theorems/af91c6c5-a91d-4832-97b5-59fa3c6d05e7
-- title:
--   Ysupp: exists has Support
-- statement:
--   The Ysupp construction uses the exists has Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/HasSupportOfIsSubquotientProdIrr.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/HasSupportOfIsSubquotientProdIrr.lean#L14-L16

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_a2.hex_25.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_d6.hex_7b.Thm_GlobalTheory_LocGL_SupportRing_exists_hasSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.MultiIrr GlobalTheory.LocGL.SupportRing
open Ysupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Ysupp.exists_hasSupport (hS : SubEmbedding) (x : IrrGL k) : ∃ s, HasSupport x.rep s := by sorry
