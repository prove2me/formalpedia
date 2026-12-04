-- Prove2me | Theorems.hex_91.hex_72.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PaddedWittNormSquare_natW_eq_padZero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare.natW_eq_padZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:46.843882+00:00
-- url     : https://prove2.me/theorems/9172d85e-3b1a-5979-ac13-4c1b974c1b30
-- title:
--   Padded Witt Norm Square: nat W eq pad Zero
-- statement:
--   The Padded Witt Norm Square construction uses the nat W eq pad Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/PaddedWittNormSquare.lean#L51-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/PaddedWittNormSquare.lean#L51-L88

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_8a.Def_Formalism_LogFactorialIndices_StatementSize
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker

theorem GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare.natW_eq_padZero {a b : ℕ} (hab : a ≤ b) {lam ν : DomWeight a} {lam' : DomWeight b} {s' s : ℤ}
    (h : IsStepWeight lam ν lam' s' s) (hg : a < b ∨ lastEntry ν = 0) (i : Fin b) :
    ((lam'.natW i : ℕ) : ℤ) = padZero b ν i := by sorry
