-- Prove2me | Theorems.hex_b1.hex_98.Thm_P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
-- name    : P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:18.003842+00:00
-- url     : https://prove2.me/theorems/b198c0f4-9dfc-5db6-a2e6-627dfc318da2
-- title:
--   P2 M Positivity Theory Loc Inh  D a D c0e04afa3cc2: P2 M Positivity Theory Loc Inh  D a D c0e04afa3cc2
-- statement:
--   The P2 M Positivity Theory Loc Inh  D a D c0e04afa3cc2 construction uses the P2 M Positivity Theory Loc Inh  D a D c0e04afa3cc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L116-L118

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2 (a : Ainf l) : Per6.θD l (Per6.aD l a) =
    ((WittVector.fontaineTheta ↥(normInteger ℂ_[l]) l (Per6.ainfMap l a) : normInteger ℂ_[l]) : ℂ_[l]) := by sorry

alias «PositivityTheory».«LocInh».«θD_aD» := P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
