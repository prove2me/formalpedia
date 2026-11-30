-- Prove2me | Theorems.hex_54.hex_85.Thm_UpperTheory_V_AlgebraTools_simpleQuad
-- name    : UpperTheory.V.AlgebraTools.simpleQuad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:45:03.987303+00:00
-- url     : https://prove2.me/theorems/54856bb1-0e8c-4a52-a5c3-c3c1226ef4a1
-- title:
--   Algebra Tools: simple Quad
-- statement:
--   The Algebra Tools construction uses the simple Quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwSimpleQuad.lean#L83-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwSimpleQuad.lean#L83-L183

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_f7.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleOrbit
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_2f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkNorm
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_bc.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.simpleQuad :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (GL (Fin n) k) M) (i j : Fin n), (j : ℕ) = i + 1 → (IsUnit (resCard k : A) → IsUnit (hk ρ (iwC k n C) (pm k n (Equiv.swap i j)))) ∧ (C = ⊤ → hk ρ (iwC k n C) (pm k n (Equiv.swap i j)) * hk ρ (iwC k n C) (pm k n (Equiv.swap i j)) = ((resCard k : A) - 1) • hk ρ (iwC k n C) (pm k n (Equiv.swap i j)) + (resCard k : A) • 1) := by sorry
