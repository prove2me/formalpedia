-- Prove2me | Theorems.hex_c5.hex_95.Thm_GroundTheory_ProfCoh_eulerChar_rangeStep
-- name    : GroundTheory.ProfCoh.eulerChar_rangeStep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:03.753803+00:00
-- url     : https://prove2.me/theorems/c59509f3-1695-5f0b-91d8-8415ba4cb53c
-- title:
--   Prof Coh: euler Char range Step
-- statement:
--   The Prof Coh construction uses the euler Char range Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L159-L167

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Rep.{u} k G} (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g))
  (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.eulerChar_rangeStep [IsDiscreteRep A] [Finite A] {P : ℕ → Prop}
    (hPdvd : ∀ m n, m ∣ n → P n → P m) (hG : HasFiniteCohomology k G P) (hA : P (Nat.card A)) :
    eulerChar (Rep.subrepresentation A D hD) =
      eulerChar (Rep.subrepresentation A _ (inf_ker_le_comap T hT D hD)) *
        eulerChar (Rep.subrepresentation A _ (map_le_comap T hT D hD)) := by sorry
