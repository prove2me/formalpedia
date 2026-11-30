-- Prove2me | Theorems.hex_d7.hex_56.Thm_GlobalTheory_CompanionTheory_Lbc_Contraction_e1
-- name    : GlobalTheory.CompanionTheory.Lbc.Contraction.e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:27:00.373244+00:00
-- url     : https://prove2.me/theorems/d756fcce-6902-5f73-8912-e8faea8a6568
-- title:
--   Contraction: e1
-- statement:
--   The Contraction construction uses the e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedIwahoriFirstIdentity.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedIwahoriFirstIdentity.lean#L10-L24

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
import Definitions.hex_fe.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriFirstIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.Contraction

theorem GlobalTheory.CompanionTheory.Lbc.Contraction.e1 : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.E1 k := by sorry
