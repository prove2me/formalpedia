-- Prove2me | Theorems.hex_66.hex_66.Thm_GlobalTheory_IntTerm_Term_At_unique
-- name    : GlobalTheory.IntTerm.Term.At.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:04:05.930874+00:00
-- url     : https://prove2.me/theorems/666655c3-df69-5231-a563-b4709bd71075
-- title:
--   At: unique
-- statement:
--   The At construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L128-L129

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E} {T' : E}
  {P : Matrix (Fin n) (Fin (r + 1)) E}

theorem GlobalTheory.IntTerm.Term.At.unique {t : Term σ J T' g P} {w w' : Point E (r + 1)} (h : t.At w) (h' : t.At w') : w = w' := by sorry
