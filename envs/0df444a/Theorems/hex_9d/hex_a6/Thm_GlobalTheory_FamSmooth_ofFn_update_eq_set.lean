-- Prove2me | Theorems.hex_9d.hex_a6.Thm_GlobalTheory_FamSmooth_ofFn_update_eq_set
-- name    : GlobalTheory.FamSmooth.ofFn_update_eq_set
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:35.051571+00:00
-- url     : https://prove2.me/theorems/9da68f4b-6ef0-51a7-bfbe-10061290f083
-- title:
--   Fam Smooth: of Fn update eq set
-- statement:
--   The Fam Smooth construction uses the of Fn update eq set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L14-L17

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n : ℕ} {k : ℕ}

theorem GlobalTheory.FamSmooth.ofFn_update_eq_set {M : Type} (f : Fin k → M) (i : Fin k) (a : M) :
    List.ofFn (Function.update f i a) = (List.ofFn f).set i a := by sorry
