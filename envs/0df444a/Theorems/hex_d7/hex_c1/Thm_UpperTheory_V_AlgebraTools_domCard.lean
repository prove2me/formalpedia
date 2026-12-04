-- Prove2me | Theorems.hex_d7.hex_c1.Thm_UpperTheory_V_AlgebraTools_domCard
-- name    : UpperTheory.V.AlgebraTools.domCard
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:10:17.997842+00:00
-- url     : https://prove2.me/theorems/d7c1f6a5-660c-5226-bd3d-55bcadef346c
-- title:
--   Algebra Tools: dom Card
-- statement:
--   The Algebra Tools construction uses the dom Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwDomCard.lean#L175-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwDomCard.lean#L175-L249

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_f5.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomSum
import Definitions.hex_8e.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermCard
import Definitions.hex_ef.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFundNorm
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_2f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkNorm
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_3c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.domCard :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (x : kˣ), IsUnif x → ∀ a : Fin n → ℤ, Antitone a → (MulAction.orbit (iwC k n C) ((pw x a : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C)).ncard = resCard k ^ (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (a p.1 - a p.2).toNat) := by sorry
