-- Prove2me | Theorems.hex_cc.hex_05.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_lift_root
-- name    : UpperTheory.V.AlgebraTools.MSplitAlg.lift_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:57.774255+00:00
-- url     : https://prove2.me/theorems/cc055972-84ae-492b-a51f-221fd7fccc89
-- title:
--   MSplit Alg: lift root
-- statement:
--   The MSplit Alg construction uses the lift root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L50-L53

import Mathlib
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSplitDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R κ : Type} [CommRing R] (P : κ → R[X]) (n : ℕ)

theorem UpperTheory.V.AlgebraTools.MSplitAlg.lift_root {A : Type} [CommRing A] [Algebra R A] (a : κ → Fin n → A)
    (h : ∀ j, ∏ i : Fin n, (X - C (a j i)) = (P j).map (algebraMap R A)) (j : κ) (i : Fin n) :
    MSplitAlg.lift P n a h (MSplitAlg.root P n j i) = a j i := by sorry
