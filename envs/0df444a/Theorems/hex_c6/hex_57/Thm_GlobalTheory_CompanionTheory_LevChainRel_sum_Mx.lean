-- Prove2me | Theorems.hex_c6.hex_57.Thm_GlobalTheory_CompanionTheory_LevChainRel_sum_Mx
-- name    : GlobalTheory.CompanionTheory.LevChainRel.sum_Mx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:11.31899+00:00
-- url     : https://prove2.me/theorems/c657c422-9901-5918-9883-59003b822e70
-- title:
--   Lev Chain Rel: sum Mx
-- statement:
--   The Lev Chain Rel construction uses the sum Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L140-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L140-L169

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.sum_Mx {lev : Fin n → ℕ} (hm : Monotone lev) (s t : Bool) {a b c d : Fin n} (hab : lev a = lev b)
    (hcd : lev c = lev d) (l k : Lt n) (hl : inUU lev l) :
    ∑ j : Lt n, Mx lev t c d l j * Mx lev s a b j k =
      (if d = l.2.1.1 then adG s a b (xor t l.1) c l.2.1.2 k else 0) -
        (if l.2.1.2 = c then adG s a b (xor t l.1) l.2.1.1 d k else 0) := by sorry
