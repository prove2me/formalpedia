-- Prove2me | Theorems.hex_c9.hex_ef.Thm_UpperTheory_V_KH_orbStep
-- name    : UpperTheory.V.KH.orbStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:23.978677+00:00
-- url     : https://prove2.me/theorems/c9ef80d1-34d0-4fb7-a245-5df927626daf
-- title:
--   KH: orb Step
-- statement:
--   The KH construction uses the orb Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/OrbStep.lean#L11-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/OrbStep.lean#L11-L67

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_08.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_OrbStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.orbStep :
    ∀ (G X : Type) [Group G] [MulAction G X] (A s : ℕ) (x : X), OrbLe G X (A + 1) → StabLe G X s →
      ∃ U V : SubMulAction G X, (∀ y, y ∈ V ↔ y ∉ U) ∧ Nonempty U ∧ MulAction.IsPretransitive G U ∧
        StabLe G U s ∧ StabLe G V s ∧ OrbLe G V A := by sorry
