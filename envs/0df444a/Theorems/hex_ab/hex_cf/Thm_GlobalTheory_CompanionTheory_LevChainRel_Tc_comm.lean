-- Prove2me | Theorems.hex_ab.hex_cf.Thm_GlobalTheory_CompanionTheory_LevChainRel_Tc_comm
-- name    : GlobalTheory.CompanionTheory.LevChainRel.Tc_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:07.659161+00:00
-- url     : https://prove2.me/theorems/abcf1da5-0247-561a-8f62-34e94b442825
-- title:
--   Lev Chain Rel: Tc comm
-- statement:
--   The Lev Chain Rel construction uses the Tc comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L302-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L302-L313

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.Tc_comm {lev : Fin n → ℕ} (hm : Monotone lev) {E1 E2 : Fin n → Fin n → Module.End ℂ V} (h : IsPairA E1 E2)
    (s t : Bool) {a b c d : Fin n} (hab : lev a = lev b) (hcd : lev c = lev d) :
    Tc lev E1 E2 s a b * Tc lev E1 E2 t c d - Tc lev E1 E2 t c d * Tc lev E1 E2 s a b =
      (if b = c then Tc lev E1 E2 (xor s t) a d else 0) - (if d = a then Tc lev E1 E2 (xor s t) c b else 0) := by sorry
