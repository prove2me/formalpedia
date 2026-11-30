-- Prove2me | Theorems.hex_d0.hex_40.Thm_UpperTheory_V_KH_torsBound_of
-- name    : UpperTheory.V.KH.torsBound_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:20.092359+00:00
-- url     : https://prove2.me/theorems/d040e859-a3e6-5d7e-a55d-d6788dcfce04
-- title:
--   KH: tors Bound of
-- statement:
--   The KH construction uses the tors Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsBoundOf.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsBoundOf.lean#L8-L45

import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_de.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsBoundOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open UpperTheory UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.V.KH.torsBound_of (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ e : ℕ, 1 ≤ e →
      ∃ A s : ℕ, 1 ≤ s ∧
        (A : ℝ) ≤ K.tBound c (2 * e) (4 * e + 4) (Module.finrank ℚ L) (discr L).natAbs ∧
        (s : ℝ) ≤ Real.exp (c * ((Module.finrank ℚ L : ℝ) * ((4 * e + 4 : ℕ) : ℝ)) ^ 2) ∧
        TorsLe (K.HGL L (4 * e + 4) (2 * e)) (bound (2 * e) A s (2 * e + 2))) :
    K.TorsBound (2 * c + 1) := by sorry
