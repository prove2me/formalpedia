-- Prove2me | Theorems.hex_9e.hex_3f.Thm_GlobalTheory_CompanionTheory_SignChain_tg_spec_pos
-- name    : GlobalTheory.CompanionTheory.SignChain.tg_spec_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:40.923249+00:00
-- url     : https://prove2.me/theorems/9e3f8148-448d-516a-bba2-51fca3db5d99
-- title:
--   Sign Chain: tg spec pos
-- statement:
--   The Sign Chain construction uses the tg spec pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L180-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L180-L223

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.tg_spec_pos {ε : SignType} (hε : ε ≠ 0) {i : Fin m} {c : Finset (Fin m → SignType)}
    (hc : IsChain SLe (↑c : Set (Fin m → SignType))) (hN : ¬ (c.filter fun e => e i = -ε).Nonempty) :
    ∃ e, (e = 0 ∨ e ∈ c) ∧ e i = 0 ∧ tg ε i c = Function.update e i ε ∧
      ∀ x ∈ c, SLe (tg ε i c) x ∨ SLe x (tg ε i c) := by sorry
