-- Prove2me | Theorems.hex_ac.hex_41.Thm_GlobalTheory_BCT_oddInert_iff
-- name    : GlobalTheory.BCT.oddInert_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:39.358639+00:00
-- url     : https://prove2.me/theorems/ac410b63-f2fb-5182-95a0-cb9049d85971
-- title:
--   BCT: odd Inert iff
-- statement:
--   The BCT construction uses the odd Inert iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SimpleTwistedTraceFormulaStable.lean#L295-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SimpleTwistedTraceFormulaStable.lean#L295-L297

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ}

theorem GlobalTheory.BCT.oddInert_iff (E : Type) [Field E] [NumberField E] [IsCMField E] :
    OddInert E ↔ ∀ w : Pl E, (2 : 𝓞 E) ∈ w.asIdeal → IsSplitAt w := by sorry
