-- Prove2me | Theorems.hex_cd.hex_d4.Thm_GlobalTheory_FiniteNearCodimOne_le_one_of_add_eq
-- name    : GlobalTheory.FiniteNearCodimOne.le_one_of_add_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:27:15.632578+00:00
-- url     : https://prove2.me/theorems/cdd42da7-4024-5e34-b367-4b0c68c93b32
-- title:
--   Finite Near Codim One: le one of add eq
-- statement:
--   The Finite Near Codim One construction uses the le one of add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFiniteRestrictNearCodimOne.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFiniteRestrictNearCodimOne.lean#L13-L23

import Mathlib
import Definitions.hex_aa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightEqOneIffClosureDimProjective
import Definitions.hex_8f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoheightOneNotMemOpen
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_70.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFiniteRestrictNearCodimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FiniteNearCodimOne

theorem GlobalTheory.FiniteNearCodimOne.le_one_of_add_eq {c : ℕ∞} {s t : WithBot ℕ∞} {D : ℕ} (h₁ : (c : WithBot ℕ∞) + s = D)
    (h₂ : ((1 : ℕ∞) : WithBot ℕ∞) + t = D) (hts : t ≤ s) : c ≤ 1 := by sorry
