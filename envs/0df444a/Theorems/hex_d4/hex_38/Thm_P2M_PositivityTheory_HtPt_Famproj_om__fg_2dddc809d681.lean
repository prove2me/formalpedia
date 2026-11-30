-- Prove2me | Theorems.hex_d4.hex_38.Thm_P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
-- name    : P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:31.974129+00:00
-- url     : https://prove2.me/theorems/d4389928-ff24-5261-b360-cb9a18ba32e9
-- title:
--   P2 M Positivity Theory Ht Pt Famproj om  fg 2dddc809d681: P2 M Positivity Theory Ht Pt Famproj om  fg 2dddc809d681
-- statement:
--   The P2 M Positivity Theory Ht Pt Famproj om  fg 2dddc809d681 construction uses the P2 M Positivity Theory Ht Pt Famproj om  fg 2dddc809d681 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L242-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L242-L243

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)

theorem P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681 [IsNoetherianRing A] : D.om'.FG := by sorry

alias «PositivityTheory».«HtPt».«Famproj».«om'_fg» := P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
