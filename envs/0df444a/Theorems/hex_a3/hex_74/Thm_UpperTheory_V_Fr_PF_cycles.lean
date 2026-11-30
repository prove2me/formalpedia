-- Prove2me | Theorems.hex_a3.hex_74.Thm_UpperTheory_V_Fr_PF_cycles
-- name    : UpperTheory.V.Fr.PF.cycles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:18.763998+00:00
-- url     : https://prove2.me/theorems/a374679c-668a-4cc2-b1e8-2f89a12f2c9c
-- title:
--   PF: cycles
-- statement:
--   The PF construction uses the cycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L188-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L188-L235

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF

theorem UpperTheory.V.Fr.PF.cycles {C K : Type} [CommRing C] [CommRing K] [Algebra C K] (I : Ideal C) (N : ℤ → Set K)
    (h0 : ∀ x ∈ N 0, ∃ c, algebraMap C K c = x)
    (hm : ∀ a b, 0 < a → b < 0 → ∀ x ∈ N a, ∀ y ∈ N b,
      x * y ∈ N (a + b) ∧ (a + b = 0 → ∃ c ∈ I, algebraMap C K c = x * y))
    (L : Multiset (ℤ × K)) (hL : ∀ p ∈ L, p.2 ∈ N p.1) (hs : (L.map Prod.fst).sum = 0) :
    ∃ c, algebraMap C K c = (L.map Prod.snd).prod ∧ ((∃ p ∈ L, p.1 ≠ 0) → c ∈ I) := by sorry
