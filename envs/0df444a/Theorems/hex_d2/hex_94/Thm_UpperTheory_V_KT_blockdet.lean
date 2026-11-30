-- Prove2me | Theorems.hex_d2.hex_94.Thm_UpperTheory_V_KT_blockdet
-- name    : UpperTheory.V.KT.blockdet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:59.617833+00:00
-- url     : https://prove2.me/theorems/d294479f-a508-4248-b9e7-ae9de672b429
-- title:
--   KT: blockdet
-- statement:
--   The KT construction uses the blockdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Blockdet.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Blockdet.lean#L6-L27

import Mathlib
import Definitions.hex_d2.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Blockdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.blockdet :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (E : Matrix ι ι ℂ) (A : ι → Matrix (Fin N) (Fin N) ℂ),
    (Matrix.of fun s t : Fin N × ι => ∑ φ, star (E φ s.2) * A φ s.1 t.1 * E φ t.2).det =
      (star E.det * E.det) ^ N * ∏ φ, (A φ).det := by sorry
