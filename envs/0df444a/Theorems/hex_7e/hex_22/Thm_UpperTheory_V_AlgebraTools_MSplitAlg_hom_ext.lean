-- Prove2me | Theorems.hex_7e.hex_22.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_hom_ext
-- name    : UpperTheory.V.AlgebraTools.MSplitAlg.hom_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:14.981057+00:00
-- url     : https://prove2.me/theorems/7e223b62-b750-4235-9f57-fab200660755
-- title:
--   MSplit Alg: hom ext
-- statement:
--   The MSplit Alg construction uses the hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L55-L57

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

theorem UpperTheory.V.AlgebraTools.MSplitAlg.hom_ext {A : Type} [CommRing A] [Algebra R A] {f g : MSplitAlg P n →ₐ[R] A}
    (h : ∀ j i, f (MSplitAlg.root P n j i) = g (MSplitAlg.root P n j i)) : f = g := by sorry
