-- Prove2me | Theorems.hex_cf.hex_da.Thm_PI_RootUnitModP_W_root_eq_one
-- name    : PI.RootUnitModP.W.root_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:21:03.528391+00:00
-- url     : https://prove2.me/theorems/cfdaa3ff-a357-51e4-8949-a28ed793e7f7
-- title:
--   W: root eq one
-- statement:
--   The W construction uses the root eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L47-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L47-L68

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain

theorem PI.RootUnitModP.W.root_eq_one {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hPp : P.IsPrime)
    (g : ℕ) (hg : g.Prime) (hg3 : 3 ≤ g) (hgP : (g : R) ∈ P) (hgP2 : (g : R) ∉ P ^ 2)
    (ζ : R) (n : ℕ) (hn : 0 < n) (hζn : ζ ^ n = 1) (hζP : ζ - 1 ∈ P) : ζ = 1 := by sorry
