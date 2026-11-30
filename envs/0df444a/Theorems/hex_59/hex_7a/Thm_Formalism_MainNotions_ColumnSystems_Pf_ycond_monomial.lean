-- Prove2me | Theorems.hex_59.hex_7a.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_monomial
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:39.238137+00:00
-- url     : https://prove2.me/theorems/597a33fa-8162-5cb1-8bc6-ba66fc7be1e8
-- title:
--   Pf: ycond monomial
-- statement:
--   The Pf construction uses the ycond monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L265-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L265-L272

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_monomial (LL : ChainLetters N) (j : ℕ) (ε : Fin N × Fin r →₀ ℕ) :
    (monomial ε (1 : K) : MvPolynomial (Fin N × Fin r) K) ∈
      YCond K (r := r) LL j ((∑ v : Fin N × Fin r, (ε v : ℤ) * (vWt LL j v.1 : ℤ) : ℤ) : WithTop ℤ) := by sorry
