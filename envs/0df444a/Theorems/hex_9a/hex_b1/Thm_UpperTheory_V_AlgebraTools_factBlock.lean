-- Prove2me | Theorems.hex_9a.hex_b1.Thm_UpperTheory_V_AlgebraTools_factBlock
-- name    : UpperTheory.V.AlgebraTools.factBlock
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:17:22.076141+00:00
-- url     : https://prove2.me/theorems/9ab197d2-5d8b-54b3-b8f2-14cb737b5911
-- title:
--   Algebra Tools: fact Block
-- statement:
--   The Algebra Tools construction uses the fact Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactBlock.lean#L359-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactBlock.lean#L359-L392

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
import Definitions.hex_d3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactBlock
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
noncomputable section
open UpperTheory.V.AlgebraTools.FactBlock

theorem UpperTheory.V.AlgebraTools.factBlock :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (i j : Fin n), (j : ℕ) = i + 1 → ∃ F : LeviFact (iwC k n C), (∀ g : GL (Fin n) k, g ∈ F.Mf ↔ ∀ a b : Fin n, a ≠ b → ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → (g : Matrix (Fin n) (Fin n) k) a b = 0) ∧ F.Pos (pm k n (Equiv.swap i j)) ∧ (∀ t : Fin n → kˣ, Dom t → F.Pos (diagT k (Fin n) t) ∧ (valuation k (t i : k) = valuation k (t j : k) → F.NormJ (diagT k (Fin n) t))) ∧ ∀ x : kˣ, IsUnif x → F.Pos (pm k n (Equiv.swap i j) * pw x (fund n j)) ∧ F.NormJ (pm k n (Equiv.swap i j) * pw x (fund n j)) := by sorry
