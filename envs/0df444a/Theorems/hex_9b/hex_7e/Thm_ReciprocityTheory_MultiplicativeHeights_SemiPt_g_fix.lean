-- Prove2me | Theorems.hex_9b.hex_7e.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_g_fix
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.g_fix
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:13:17.326635+00:00
-- url     : https://prove2.me/theorems/9b7e5357-ebf9-4f46-810c-9a732688acaa
-- title:
--   Semi Pt: g fix
-- statement:
--   The Semi Pt construction uses the g fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegG.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegG.lean#L18-L24

import Definitions.hex_bf.hex_42.Def_ReciprocityTheory_SemistableReduction_SemiDegF
import Definitions.hex_f0.hex_ee.Def_ReciprocityTheory_SemistableReduction_SemiDegG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.g_fix {K : Type} [Field K] [NumberField K] {r : ℕ} (S : HermForm K r)
    (P : Matrix (Fin r) (Fin r) K) (m : ℕ) (g : Fin r → K)
    (hJ : (P.map S.c)ᵀ * S.G * P = wittMat r m g) (i : Fin r) (h1 : m ≤ (i : ℕ))
    (h2 : (i : ℕ) + m < r) : S.c (g i) = g i := by sorry
