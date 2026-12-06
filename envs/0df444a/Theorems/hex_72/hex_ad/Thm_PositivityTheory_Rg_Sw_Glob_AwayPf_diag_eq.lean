-- Prove2me | Theorems.hex_72.hex_ad.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_diag_eq
-- name    : PositivityTheory.Rg.Sw.Glob.AwayPf.diag_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:38.836832+00:00
-- url     : https://prove2.me/theorems/72adc367-520b-5bcf-badc-33d7d40b787b
-- title:
--   Away Pf: diag eq
-- statement:
--   The Away Pf construction uses the diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInC.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInC.lean#L10-L16

import Definitions.hex_b0.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInB
import Definitions.hex_4e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate SchwartzMap ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AwayPf

theorem PositivityTheory.Rg.Sw.Glob.AwayPf.diag_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    (Mᴴ * A * M) j j = star (fun a => M a j) ⬝ᵥ (A *ᵥ fun a => M a j) := by sorry
