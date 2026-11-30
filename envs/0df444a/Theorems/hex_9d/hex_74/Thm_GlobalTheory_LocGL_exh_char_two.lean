-- Prove2me | Theorems.hex_9d.hex_74.Thm_GlobalTheory_LocGL_exh_char_two
-- name    : GlobalTheory.LocGL.exh_char_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:21:51.462132+00:00
-- url     : https://prove2.me/theorems/9d743042-acc8-5a6d-9814-5529089f4b94
-- title:
--   Loc GL: exh char two
-- statement:
--   The Loc GL construction uses the exh char two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExhUnipRadOne.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExhUnipRadOne.lean#L87-L94

import Mathlib
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Definitions.hex_f4.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExhUnipRadOne_e9c494e0d52b1fb0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.exh_char_two {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    ∃ 𝔪 : Multiset (Segment k), IsL 𝔪 (IrrGL.rep ⟨2, (IrrRep.det (Fin 2) η hη).cl⟩) := by sorry
