-- Prove2me | Theorems.hex_c7.hex_80.Thm_GlobalTheory_CompanionTheory_ChainInd_exists_least
-- name    : GlobalTheory.CompanionTheory.ChainInd.exists_least
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:21.692342+00:00
-- url     : https://prove2.me/theorems/c780d7a6-d2e2-5bd9-a079-6fcc1109592b
-- title:
--   Chain Ind: exists least
-- statement:
--   The Chain Ind construction uses the exists least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L12-L36

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {V : Type} [Fintype V] [DecidableEq V]

theorem GlobalTheory.CompanionTheory.ChainInd.exists_least (R : V → V → Prop) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (B : Finset V) (hne : B.Nonempty) (hc : IsChain R (↑B : Set V)) : ∃ e ∈ B, ∀ x ∈ B, R e x := by sorry
