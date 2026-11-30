-- Prove2me | Theorems.hex_d9.hex_fe.Thm_RootFieldNumerics_L3_degFl_monomial_one
-- name    : RootFieldNumerics.L3.degFl_monomial_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:59:14.646146+00:00
-- url     : https://prove2.me/theorems/d9fe4dd1-0625-4b92-b2c3-a1b1336f4a78
-- title:
--   L3: deg Fl monomial one
-- statement:
--   The L3 construction uses the deg Fl monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L34-L41

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_6f.hex_fb.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsDegreeOneClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.L3
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem RootFieldNumerics.L3.degFl_monomial_one [DecidableEq Ψ] :
    degFl (monomial (permExp (1 : Ψ → Equiv.Perm (Fin N))) ((-1 : ℝ) ^ dimFl Ψ N)) = 1 := by sorry
