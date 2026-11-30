-- Prove2me | Theorems.hex_7b.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:57:11.460049+00:00
-- url     : https://prove2.me/theorems/7bce55e5-09e3-4e4c-8e63-96d530487c85
-- title:
--   Pf: ycond prod
-- statement:
--   The Pf construction uses the ycond prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L207-L215

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_prod (LL : ChainLetters N) (j : ℕ) {ι : Type} (s : Finset ι) (z : ι → ℤ)
    (f : ι → MvPolynomial (Fin N × Fin r) K) (hf : ∀ i ∈ s, f i ∈ YCond K (r := r) LL j (z i : WithTop ℤ)) :
    ∏ i ∈ s, f i ∈ YCond K (r := r) LL j ((∑ i ∈ s, z i : ℤ) : WithTop ℤ) := by sorry
