-- Prove2me | Theorems.hex_4c.hex_5c.Thm_Formalism_MainNotions_GramProductBounds_submatrix_triple_mul_of_triangular
-- name    : Formalism.MainNotions.GramProductBounds.submatrix_triple_mul_of_triangular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:56.000579+00:00
-- url     : https://prove2.me/theorems/4c5c2c04-dbfd-5ff7-8bdb-ec4e0de49597
-- title:
--   Gram Product Bounds: submatrix triple mul of triangular
-- statement:
--   The Gram Product Bounds construction uses the submatrix triple mul of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L29-L43

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K]

theorem Formalism.MainNotions.GramProductBounds.submatrix_triple_mul_of_triangular {n l : ℕ} (hl : l ≤ n) (A Z B : Matrix (Fin n) (Fin n) K)
    (hA : ∀ a b : Fin n, a < b → A a b = 0) (hB : ∀ a b : Fin n, b < a → B a b = 0) :
    (A * Z * B).submatrix (Fin.castLE hl) (Fin.castLE hl) =
      A.submatrix (Fin.castLE hl) (Fin.castLE hl) * Z.submatrix (Fin.castLE hl) (Fin.castLE hl) *
        B.submatrix (Fin.castLE hl) (Fin.castLE hl) := by sorry
