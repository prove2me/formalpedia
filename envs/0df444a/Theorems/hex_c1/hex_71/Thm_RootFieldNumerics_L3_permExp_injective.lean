-- Prove2me | Theorems.hex_c1.hex_71.Thm_RootFieldNumerics_L3_permExp_injective
-- name    : RootFieldNumerics.L3.permExp_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:58:51.91764+00:00
-- url     : https://prove2.me/theorems/c1718469-c9b3-4370-9c9b-83a101713d64
-- title:
--   L3: perm Exp injective
-- statement:
--   The L3 construction uses the perm Exp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L14-L24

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

theorem RootFieldNumerics.L3.permExp_injective :
    Function.Injective (permExp : (Ψ → Equiv.Perm (Fin N)) → (Ψ × Fin N) →₀ ℕ) := by sorry
