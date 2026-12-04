-- Prove2me | Theorems.hex_c1.hex_f5.Thm_UpperTheory_V_Ws_Gys_rootCharacters_ne_one_at_basepoint
-- name    : UpperTheory.V.Ws.Gys.rootCharacters_ne_one_at_basepoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:30.518027+00:00
-- url     : https://prove2.me/theorems/c1f51d15-9ea4-507d-8672-419a600c4fbc
-- title:
--   Gys: root Characters ne one at basepoint
-- statement:
--   The Gys construction uses the root Characters ne one at basepoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/RootCharactersNeOneAtBasepoint.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/RootCharactersNeOneAtBasepoint.lean#L12-L35

import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_RootCharactersNeOneAtBasepoint
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Gys.rootCharacters_ne_one_at_basepoint :
    ∀ {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] (Φ : Fr O Γ) (a : O →+* k), Φ.Ok a → a (Φ.rt (-wAl) Φ.g0) ≠ 1 ∧ a (Φ.rt (-wPs) Φ.g0) ≠ 1 ∧ a (Φ.rt (-wAl + -wPs) Φ.g0) ≠ 1 := by sorry
