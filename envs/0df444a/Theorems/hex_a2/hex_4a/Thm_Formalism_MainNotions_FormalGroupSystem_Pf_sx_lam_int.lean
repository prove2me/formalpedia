-- Prove2me | Theorems.hex_a2.hex_4a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_lam_int
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_lam_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:59.907818+00:00
-- url     : https://prove2.me/theorems/a24a29b0-1221-5905-a6af-9260331a96d6
-- title:
--   Pf: sx lam int
-- statement:
--   The Pf construction uses the sx lam int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SxMuAltInt.lean#L13-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SxMuAltInt.lean#L13-L91

import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence (altR)
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_lam_int (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K')) (n : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff n (lamF p vp) = (z : K') ∧
      (p : ℤ) ∣ z - ((if n = 1 then 1 else 0) + (if n = p ^ 2 then 1 else 0)) := by sorry
