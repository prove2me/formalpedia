-- Prove2me | Theorems.hex_cf.hex_60.Thm_Formalism_L2_PairingIndexBounds_Eq_J_sum_reps_perm
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.sum_reps_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:41.049931+00:00
-- url     : https://prove2.me/theorems/cf60e18d-37cc-5992-bab5-ae170fa4f640
-- title:
--   J: sum reps perm
-- statement:
--   The J construction uses the sum reps perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/CardSmulMem.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/CardSmulMem.lean#L14-L34

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Eq.J.sum_reps_perm {M P : AddSubgroup V} {S : Finset V} (hS : IsReps M P S) (ℓ : V → V)
    (hP : ∀ x ∈ P, ℓ x ∈ P) (hinj : ∀ x ∈ P, ∀ y ∈ P, ℓ x - ℓ y ∈ M → x - y ∈ M)
    (f : V → ℂ) (hf : ∀ x ∈ P, ∀ y ∈ M, f (x + y) = f x) :
    ∑ x ∈ S, f (ℓ x) = ∑ x ∈ S, f x := by sorry
