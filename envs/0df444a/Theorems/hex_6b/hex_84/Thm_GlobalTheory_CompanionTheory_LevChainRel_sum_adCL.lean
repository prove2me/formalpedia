-- Prove2me | Theorems.hex_6b.hex_84.Thm_GlobalTheory_CompanionTheory_LevChainRel_sum_adCL
-- name    : GlobalTheory.CompanionTheory.LevChainRel.sum_adCL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:09.117258+00:00
-- url     : https://prove2.me/theorems/6b849290-9daf-5aee-a9a1-6e05317d0e3f
-- title:
--   Lev Chain Rel: sum ad CL
-- statement:
--   The Lev Chain Rel construction uses the sum ad CL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L121-L138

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

theorem GlobalTheory.CompanionTheory.LevChainRel.sum_adCL {lev : Fin n → ℕ} (hm : Monotone lev) (s : Bool) {p q : Fin n} (hpq : lev p = lev q) (l : Lt n)
    (hl : inUU lev l) (G : Bool → Fin n → Fin n → ℂ) :
    ∑ j : Lt n, adCL s p q l j * G j.1 j.2.1.1 j.2.1.2 =
      (if q = l.2.1.1 then G (xor s l.1) p l.2.1.2 else 0) -
        (if l.2.1.2 = p then G (xor s l.1) l.2.1.1 q else 0) := by sorry
