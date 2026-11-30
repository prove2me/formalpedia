-- Prove2me | Theorems.hex_c3.hex_a4.Thm_UpperTheory_V_AlgebraTools_powerSeries_equiv_of_complete_dvr
-- name    : UpperTheory.V.AlgebraTools.powerSeries_equiv_of_complete_dvr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:18.704091+00:00
-- url     : https://prove2.me/theorems/c3a4d756-ebb5-4cab-9880-c6338d697316
-- title:
--   Algebra Tools: power Series equiv of complete dvr
-- statement:
--   The Algebra Tools construction uses the power Series equiv of complete dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDvrPs.lean#L6-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDvrPs.lean#L6-L189

import Mathlib
import Definitions.hex_cf.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDvrPs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 400000

theorem UpperTheory.V.AlgebraTools.powerSeries_equiv_of_complete_dvr :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
      (p : ℕ) [Fact p.Prime] [CharP A p] [Finite (ResidueField A)] (t : A), Irreducible t →
      ∃ e : PowerSeries (ResidueField A) ≃+* A, e PowerSeries.X = t ∧
        ∀ c, residue A (e (PowerSeries.C c)) = c := by sorry
