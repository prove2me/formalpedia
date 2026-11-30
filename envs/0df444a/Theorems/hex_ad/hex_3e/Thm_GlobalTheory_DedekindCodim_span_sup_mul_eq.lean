-- Prove2me | Theorems.hex_ad.hex_3e.Thm_GlobalTheory_DedekindCodim_span_sup_mul_eq
-- name    : GlobalTheory.DedekindCodim.span_sup_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:38:31.484714+00:00
-- url     : https://prove2.me/theorems/ad3e329b-c3b8-4dd9-ae9d-cae3df0d64cb
-- title:
--   Dedekind Codim: span sup mul eq
-- statement:
--   The Dedekind Codim construction uses the span sup mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L38-L50

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem GlobalTheory.DedekindCodim.span_sup_mul_eq (I P : Ideal A) (hI : I ≠ ⊥) (hP : P.IsMaximal) (x : A) (hx : x ∈ I)
    (hxP : x ∉ I * P) : Ideal.span {x} ⊔ I * P = I := by sorry
