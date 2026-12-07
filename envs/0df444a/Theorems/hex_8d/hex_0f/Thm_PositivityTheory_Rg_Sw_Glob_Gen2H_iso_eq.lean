-- Prove2me | Theorems.hex_8d.hex_0f.Thm_PositivityTheory_Rg_Sw_Glob_Gen2H_iso_eq
-- name    : PositivityTheory.Rg.Sw.Glob.Gen2H.iso_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:59.966511+00:00
-- url     : https://prove2.me/theorems/8d0fd07d-4580-5184-b115-58c6050ad861
-- title:
--   Gen2 H: iso eq
-- statement:
--   The Gen2 H construction uses the iso eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L121-L126

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_2a.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_BlockLowerRightMulBlockMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.StdUnn
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Gen2H
variable {k : Type} [Field k] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Gen2H.iso_eq (σ : k →+* k) (u u' : Fin n → k) (X Y : Matrix (Fin n) (Fin n) k) :
    ∑ i, (u ᵥ* X) i * σ ((u' ᵥ* Y) i) = u ⬝ᵥ ((X * Formalism.UG.cT σ Y) *ᵥ (fun l => σ (u' l))) := by sorry
