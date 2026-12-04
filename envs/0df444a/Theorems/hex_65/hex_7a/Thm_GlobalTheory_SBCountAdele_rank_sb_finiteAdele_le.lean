-- Prove2me | Theorems.hex_65.hex_7a.Thm_GlobalTheory_SBCountAdele_rank_sb_finiteAdele_le
-- name    : GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:15:14.747588+00:00
-- url     : https://prove2.me/theorems/657a22e8-e401-578e-b365-e10edd924b58
-- title:
--   SBCount Adele: rank sb finite Adele le
-- statement:
--   The SBCount Adele construction uses the rank sb finite Adele le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankSchwartzBruhatLeAleph0.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankSchwartzBruhatLeAleph0.lean#L10-L15

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_19.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatFinitePlaceCompletionLeAleph0
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
open GlobalTheory GlobalTheory.SBCountAdele

theorem GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le :
    ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ],
      Module.rank ℂ (SB (κ → Af F)) ≤ Cardinal.aleph0 := by sorry
