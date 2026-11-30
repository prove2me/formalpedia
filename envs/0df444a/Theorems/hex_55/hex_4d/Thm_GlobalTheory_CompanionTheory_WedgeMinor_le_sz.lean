-- Prove2me | Theorems.hex_55.hex_4d.Thm_GlobalTheory_CompanionTheory_WedgeMinor_le_sz
-- name    : GlobalTheory.CompanionTheory.WedgeMinor.le_sz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:21:47.566257+00:00
-- url     : https://prove2.me/theorems/554dc171-af4a-40be-a5ca-c3c4d875f24c
-- title:
--   Wedge Minor: le sz
-- statement:
--   The Wedge Minor construction uses the le sz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicativityFinitePlaces.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicativityFinitePlaces.lean#L24-L26

import Mathlib
import Definitions.hex_29.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_WedgeSub
import Definitions.hex_7e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeMinor

theorem GlobalTheory.CompanionTheory.WedgeMinor.le_sz {K ι κ : Type} [NormedField K] [Finite ι] [Finite κ] (g : Matrix ι κ K)
    (i : ι) (j : κ) : ‖g i j‖ ≤ sz g := by sorry
