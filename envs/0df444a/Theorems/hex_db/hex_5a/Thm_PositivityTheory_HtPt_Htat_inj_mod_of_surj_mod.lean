-- Prove2me | Theorems.hex_db.hex_5a.Thm_PositivityTheory_HtPt_Htat_inj_mod_of_surj_mod
-- name    : PositivityTheory.HtPt.Htat.inj_mod_of_surj_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:50:26.733868+00:00
-- url     : https://prove2.me/theorems/db5a1de7-22df-46c7-af26-692b0a09c8a8
-- title:
--   Htat: inj mod of surj mod
-- statement:
--   The Htat construction uses the inj mod of surj mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLat.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLat.lean#L10-L31

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_8e.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem PositivityTheory.HtPt.Htat.inj_mod_of_surj_mod {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (f : M →ₗ[ℤ] M) (q : ℕ)
    (hs : ∀ a, ∃ z b, a = f z + q • b) (z b : M) (h : f z = q • b) : ∃ z', z = q • z' := by sorry
