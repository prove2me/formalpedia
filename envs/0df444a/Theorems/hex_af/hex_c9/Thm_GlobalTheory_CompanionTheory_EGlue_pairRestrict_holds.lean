-- Prove2me | Theorems.hex_af.hex_c9.Thm_GlobalTheory_CompanionTheory_EGlue_pairRestrict_holds
-- name    : GlobalTheory.CompanionTheory.EGlue.pairRestrict_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:11.351146+00:00
-- url     : https://prove2.me/theorems/afc9bcf5-9912-5807-85c0-d62adc4c7760
-- title:
--   EGlue: pair Restrict holds
-- statement:
--   The EGlue construction uses the pair Restrict holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairRestriction.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairRestriction.lean#L42-L54

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInf
import Definitions.hex_c3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue

theorem GlobalTheory.CompanionTheory.EGlue.pairRestrict_holds : PairRestrict := by sorry
