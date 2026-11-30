-- Prove2me | Theorems.hex_b7.hex_17.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_prod_root
-- name    : UpperTheory.V.AlgebraTools.MSplitAlg.prod_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:09.125621+00:00
-- url     : https://prove2.me/theorems/b7179dba-7cf1-4dee-a2e1-4e97c73f460a
-- title:
--   MSplit Alg: prod root
-- statement:
--   The MSplit Alg construction uses the prod root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MSplitDefs.lean#L20-L29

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

theorem UpperTheory.V.AlgebraTools.MSplitAlg.prod_root (j : κ) :
    ∏ i : Fin n, (X - C (MSplitAlg.root P n j i)) = (P j).map (algebraMap R (MSplitAlg P n)) := by sorry
