-- Prove2me | Theorems.hex_5b.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_factor
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:56:57.046396+00:00
-- url     : https://prove2.me/theorems/5b8df27b-f49e-58bf-9842-67ed014a9814
-- title:
--   Pf: ycond factor
-- statement:
--   The Pf construction uses the ycond factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L91-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L91-L141

import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_7c.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondFactor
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
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G.PolBridge Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_factor (D : Formalism.BasicNotions.D7) {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r] (LL : ChainLetters N) (jj : ℕ)
    (M : WithTop ℤ) (Gu Gr : MvPolynomial (Fin N × Fin r) K) (dr : Fin N → ℕ) (hr : Gr ∈ Pol K r dr) (hne : Gr ≠ 0)
    (h : Gu * Gr ∈ YCond K (r := r) LL jj M) (cov : ℕ) (hcov : ∑ i, (if LL.vec i then 0 else dr i) ≤ cov) :
    Gu ∈ YCond K (r := r) LL jj (M + ((cov : ℤ) : WithTop ℤ)) := by sorry
