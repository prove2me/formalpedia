-- Prove2me | Theorems.hex_8f.hex_da.Thm_GlobalTheory_DedekindCodim_finite_quot
-- name    : GlobalTheory.DedekindCodim.finite_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:09.862322+00:00
-- url     : https://prove2.me/theorems/8fda9b98-9f94-4e82-af33-7e0f82dbefb9
-- title:
--   Dedekind Codim: finite quot
-- statement:
--   The Dedekind Codim construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L143-L144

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

theorem GlobalTheory.DedekindCodim.finite_quot (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite k (A ⧸ I) := by sorry
