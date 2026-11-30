-- Prove2me | Theorems.hex_97.hex_8a.Thm_UpperTheory_V_KH_fullEnum
-- name    : UpperTheory.V.KH.fullEnum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:26:16.48007+00:00
-- url     : https://prove2.me/theorems/978a4c66-ffae-450d-9abb-29e90d6b5010
-- title:
--   KH: full Enum
-- statement:
--   The KH construction uses the full Enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FullEnum.lean#L5-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FullEnum.lean#L5-L48

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_1b.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FullEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.fullEnum :
    ∀ (ι : Type) [Finite ι] (b : Set (ι →₀ ℤ)), LinearIndepOn ℤ id b →
      (∀ k : ι, ∃ n : ℤ, n ≠ 0 ∧ n • Finsupp.single k (1 : ℤ) ∈ Submodule.span ℤ b) →
      ∃ v : ι → (ι →₀ ℤ), LinearIndependent ℤ v ∧ Set.range v = b := by sorry
