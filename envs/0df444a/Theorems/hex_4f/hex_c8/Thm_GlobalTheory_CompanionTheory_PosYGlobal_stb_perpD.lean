-- Prove2me | Theorems.hex_4f.hex_c8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_perpD
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.stb_perpD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:31.154714+00:00
-- url     : https://prove2.me/theorems/4fc8828c-d16c-55b4-b1ea-82950b6382ec
-- title:
--   Pos YGlobal: stb perp D
-- statement:
--   The Pos YGlobal construction uses the stb perp D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L76-L89

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.PosYGlobal.stb_perpD {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) :
    Stb d (perpD (conjE E) d B) := by sorry
