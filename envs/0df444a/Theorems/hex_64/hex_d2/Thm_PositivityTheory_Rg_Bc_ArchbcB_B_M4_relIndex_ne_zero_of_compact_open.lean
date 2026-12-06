-- Prove2me | Theorems.hex_64.hex_d2.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_relIndex_ne_zero_of_compact_open
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.relIndex_ne_zero_of_compact_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:13:41.638551+00:00
-- url     : https://prove2.me/theorems/64d29157-37d2-58bf-9ebc-ae2268d529c0
-- title:
--   M4: rel Index ne zero of compact open
-- statement:
--   The M4 construction uses the rel Index ne zero of compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L53-L58

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.relIndex_ne_zero_of_compact_open [TopologicalSpace G] [IsTopologicalGroup G] {C U : Subgroup G}
    (hC : IsCompact (C : Set G)) (hU : IsOpen (U : Set G)) : U.relIndex C ≠ 0 := by sorry
