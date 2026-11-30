-- Prove2me | Theorems.hex_6d.hex_13.Thm_GlobalTheory_ConjugationEquiv_coe_conjEquiv
-- name    : GlobalTheory.ConjugationEquiv.coe_conjEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:47.754125+00:00
-- url     : https://prove2.me/theorems/6d1328bc-9eb9-4ca4-8a77-580f8eb79107
-- title:
--   Conjugation Equiv: coe conj Equiv
-- statement:
--   The Conjugation Equiv construction uses the coe conj Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CoeConjEquivSymm.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CoeConjEquivSymm.lean#L26-L27

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugationEquiv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConjugationEquiv.coe_conjEquiv (N : Subgroup G) (b : G) (hb : ∀ u : G, u ∈ N ↔ b * u * b⁻¹ ∈ N)
    (u : N) : ((conjEquiv N b hb u : N) : G) = b * (u : G) * b⁻¹ := by sorry

attribute [defeq] GlobalTheory.ConjugationEquiv.coe_conjEquiv
