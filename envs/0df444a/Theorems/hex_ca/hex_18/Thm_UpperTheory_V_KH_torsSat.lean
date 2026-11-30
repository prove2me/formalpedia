-- Prove2me | Theorems.hex_ca.hex_18.Thm_UpperTheory_V_KH_torsSat
-- name    : UpperTheory.V.KH.torsSat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:31.105916+00:00
-- url     : https://prove2.me/theorems/ca182e23-881a-52f7-8ee0-ba6a3cb0137a
-- title:
--   KH: tors Sat
-- statement:
--   The KH construction uses the tors Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsSat.lean#L41-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsSat.lean#L41-L68

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_0e.hex_4b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsSatMult
import Definitions.hex_3e.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.torsSat :
    ∀ (M ι : Type) [AddCommGroup M] [IsAddTorsionFree M] (L : Set M) (v : ι → M) (B : ℕ),
      LinearIndependent ℤ v →
      (∀ x ∈ L, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ (Set.range v ∩ L)) →
      CardLe (M ⧸ Submodule.span ℤ (Set.range v)) B → TorsLe (M ⧸ Submodule.span ℤ L) B := by sorry
