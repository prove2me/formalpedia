-- Prove2me | Theorems.hex_4b.hex_96.Thm_UpperTheory_V_Ws_Gys_ob
-- name    : UpperTheory.V.Ws.Gys.ob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:45:41.093822+00:00
-- url     : https://prove2.me/theorems/4b96ae01-ac80-516d-9ffd-a7671d8c2cd4
-- title:
--   Gys: ob
-- statement:
--   The Gys construction uses the ob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/SuppMMono.lean#L126-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/SuppMMono.lean#L126-L232

import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SuppMMono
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

theorem UpperTheory.V.Ws.Gys.ob :
    ∀ {O Γ R : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [CommRing R] (Φ : Fr O Γ) (a : O →+* R), Φ.Ok a → (∀ v, ∀ s ∈ Φ.Mu v, s ∈ Φ.Gv v ∧ ∀ i, a (Φ.χ i s) = 1) → ∀ (x y z : Γ → R) (m n : Φ.ι → R),
      Φ.Coc a (-wAl) x → x Φ.g0 = 0 → Φ.LocTriv a (-wAl) x m → Φ.Coc a (-wPs) y → y Φ.g0 = 0 → Φ.LocTriv a (-wPs) y n →
      Φ.Cup a (-wAl) (-wPs) x y z m → z Φ.g0 = 0 →
        ∃ s : PD Φ.ι Γ R, Φ.IsRes a s ∧ s.In qQ ∧ (∀ g, s.r g 1 0 = x g * a (Φ.χ 0 g)) ∧ (∀ v, s.n v 1 0 = m v) ∧
          (∀ g, s.r g 2 0 = y g * a (Φ.χ 0 g)) ∧ ∀ v, s.n v 2 0 = n v := by sorry
