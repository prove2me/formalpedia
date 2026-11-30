-- Prove2me | Theorems.hex_67.hex_0b.Thm_Formalism_ELL_MultiplicativeWeight_W_pow
-- name    : Formalism.ELL.MultiplicativeWeight.W_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:34.905574+00:00
-- url     : https://prove2.me/theorems/670b2cc0-6056-4d1f-b82d-aaca5eff3cb6
-- title:
--   Multiplicative Weight: W pow
-- statement:
--   The Multiplicative Weight construction uses the W pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CompExp.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CompExp.lean#L39-L43

import Mathlib
import Definitions.hex_f6.hex_78.Def_Formalism_EllipticTorsion_CompExpWeight
import Definitions.hex_4d.hex_e6.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CompExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsUltrametricDist
universe u
open Formalism Formalism.ELL Formalism.ELL.MultiplicativeWeight
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type} (c : ℝ)
variable {c}

theorem Formalism.ELL.MultiplicativeWeight.W_pow (hc : 0 < c) (hc1 : c ≤ 1) {w : ℤ} {f : MvPowerSeries σ K} (hf : W c w f) (n : ℕ) :
    W c (n * w) (f ^ n) := by sorry
