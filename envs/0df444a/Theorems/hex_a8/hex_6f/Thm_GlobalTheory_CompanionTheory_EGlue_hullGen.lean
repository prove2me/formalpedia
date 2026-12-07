-- Prove2me | Theorems.hex_a8.hex_6f.Thm_GlobalTheory_CompanionTheory_EGlue_hullGen
-- name    : GlobalTheory.CompanionTheory.EGlue.hullGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:04.120706+00:00
-- url     : https://prove2.me/theorems/a86fc9de-a109-5a71-b910-0bfe7241d24a
-- title:
--   EGlue: hull Gen
-- statement:
--   The EGlue construction uses the hull Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HullGeneration.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HullGeneration.lean#L27-L39

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_3c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HullGeneration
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
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue

theorem GlobalTheory.CompanionTheory.EGlue.hullGen : HullGen := by sorry
