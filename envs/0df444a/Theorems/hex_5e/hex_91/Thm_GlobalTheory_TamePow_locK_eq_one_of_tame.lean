-- Prove2me | Theorems.hex_5e.hex_91.Thm_GlobalTheory_TamePow_locK_eq_one_of_tame
-- name    : GlobalTheory.TamePow.locK_eq_one_of_tame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:30:31.526304+00:00
-- url     : https://prove2.me/theorems/5e91c68c-8357-5de6-9965-aa4bee6b66a2
-- title:
--   Tame Pow: loc K eq one of tame
-- statement:
--   The Tame Pow construction uses the loc K eq one of tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsPowLocKMulInf.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsPowLocKMulInf.lean#L13-L23

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.TamePow
open Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.TamePow.locK_eq_one_of_tame (χ : HChar L) {v : HeightOneSpectrum (𝓞 L)} (h : χ.TameAt v) (y : Lˣ)
    (h2 : v.valuation L (y : L) = 1) (h1 : v.valuation L ((y : L) - 1) ≤ WithZero.exp (-1 : ℤ)) :
    χ.locK v y = 1 := by sorry
