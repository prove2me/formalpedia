-- Prove2me | Theorems.hex_d8.hex_db.Thm_GlobalTheory_QuotientSupportBaseChange_mem_support_quotient_iff
-- name    : GlobalTheory.QuotientSupportBaseChange.mem_support_quotient_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:09.846857+00:00
-- url     : https://prove2.me/theorems/d8db9662-c2c6-43f7-aa38-7e05e8256f22
-- title:
--   Quotient Support Base Change: mem support quotient iff
-- statement:
--   The Quotient Support Base Change construction uses the mem support quotient iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientIff.lean#L44-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientIff.lean#L44-L71

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TensorProduct
open GlobalTheory GlobalTheory.QuotientSupportBaseChange

theorem GlobalTheory.QuotientSupportBaseChange.mem_support_quotient_iff (R S R' S' : CommRingCat.{0}) (qa : R ⟶ S) (ba : R ⟶ R')
    (ga : S ⟶ S') (qa' : R' ⟶ S') (h : IsPushout qa ba ga qa') (hfin : qa.hom.Finite)
    {ι : Type} (s : ι → S) (p : PrimeSpectrum R') :
    ((letI := qa'.hom.toAlgebra; p ∈ Module.support R'
        (S' ⧸ Submodule.span R' (Set.range (fun i => ga.hom (s i))))) ↔
      (letI := qa.hom.toAlgebra; PrimeSpectrum.comap ba.hom p ∈ Module.support R
        (S ⧸ Submodule.span R (Set.range s)))) := by sorry
