-- Prove2me | Theorems.hex_98.hex_70.Thm_GlobalTheory_T_rank_schwartz_bruhat_le_aleph0
-- name    : GlobalTheory.T.rank_schwartz_bruhat_le_aleph0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:50:50.129066+00:00
-- url     : https://prove2.me/theorems/9870ca1d-ec9b-5a93-94f1-3ee7451c9458
-- title:
--   T: rank schwartz bruhat le aleph0
-- statement:
--   The T construction uses the rank schwartz bruhat le aleph0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankSchwartzBruhatLeAleph0Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankSchwartzBruhatLeAleph0Statement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0
import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_schwartz_bruhat_le_aleph0 : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], Module.rank ℂ (SB (κ → Af F)) ≤ Cardinal.aleph0 := by sorry
