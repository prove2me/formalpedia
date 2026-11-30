-- Prove2me | Theorems.hex_c4.hex_7d.Thm_P2M_GlobalTheory_T_mem_support_quotient_span_iff_of_isPushout__e1cd7d7bb2e4
-- name    : P2M_GlobalTheory_T_mem_support_quotient_span_iff_of_isPushout__e1cd7d7bb2e4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:51.364219+00:00
-- url     : https://prove2.me/theorems/c47dd408-80fb-5a47-ae2a-51d35f1e0f75
-- title:
--   P2 M Global Theory T mem support quotient span iff of is Pushout  e1cd7d7bb2e4: P2 M Global Theory T mem support quotient span iff of is Pushout  e1cd7d7bb2e4
-- statement:
--   The P2 M Global Theory T mem support quotient span iff of is Pushout  e1cd7d7bb2e4 construction uses the P2 M Global Theory T mem support quotient span iff of is Pushout  e1cd7d7bb2e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientSpanIffOfIsPushoutStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientSpanIffOfIsPushoutStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushout
import Mathlib
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_support_quotient_span_iff_of_isPushout__e1cd7d7bb2e4 : ∀ (R S R' S' : CommRingCat.{0}) (qa : R ⟶ S) (ba : R ⟶ R') (ga : S ⟶ S') (qa' : R' ⟶ S'), IsPushout qa ba ga qa' → qa.hom.Finite → ∀ {ι : Type} (s : ι → S) (p : PrimeSpectrum R'), ((letI := qa'.hom.toAlgebra; p ∈ Module.support R' (S' ⧸ Submodule.span R' (Set.range (fun i => ga.hom (s i))))) ↔ (letI := qa.hom.toAlgebra; PrimeSpectrum.comap ba.hom p ∈ Module.support R (S ⧸ Submodule.span R (Set.range s)))) := by sorry

alias «GlobalTheory».«T».«mem_support_quotient_span_iff_of_isPushout'» := P2M_GlobalTheory_T_mem_support_quotient_span_iff_of_isPushout__e1cd7d7bb2e4
