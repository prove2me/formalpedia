-- Prove2me | Theorems.hex_84.hex_26.Thm_GlobalTheory_Mem_Top_exists_du_nat
-- name    : GlobalTheory.Mem.Top.exists_du_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:51:26.909716+00:00
-- url     : https://prove2.me/theorems/84267f0e-b94e-55c7-b0df-8d1517d6f707
-- title:
--   Top: exists du nat
-- statement:
--   The Top construction uses the exists du nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RecExGOfRecAtG.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RecExGOfRecAtG.lean#L13-L20

import Mathlib
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Definitions.hex_9e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DsPPosAndLower
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.exists_du_nat (eps : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) : ∃ x0 : ℝ, ∀ (s : Scale) (C : FC) (cD ch : ℝ) (P : PreCh) (q1 : ℕ)
    (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool), s.eps = eps → x0 ≤ s.x → ChOK s C cD ch P q1 a b c →
    ∃ du : P.Word → ℕ, (∀ u, 0 < du u) ∧ ∀ u, (du u : ℝ) = duP P u := by sorry
