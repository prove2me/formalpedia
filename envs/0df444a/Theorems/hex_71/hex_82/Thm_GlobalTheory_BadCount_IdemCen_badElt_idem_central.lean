-- Prove2me | Theorems.hex_71.hex_82.Thm_GlobalTheory_BadCount_IdemCen_badElt_idem_central
-- name    : GlobalTheory.BadCount.IdemCen.badElt_idem_central
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:30.825777+00:00
-- url     : https://prove2.me/theorems/71823afd-35c9-5363-8a7b-527eb58b3213
-- title:
--   Idem Cen: bad Elt idem central
-- statement:
--   The Idem Cen construction uses the bad Elt idem central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L103-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L103-L115

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.IdemCen
variable (D : D7)
attribute [local instance] GlobalTheory.BadCount.IdemCen.neZeroTypePrime
variable {D}

theorem GlobalTheory.BadCount.IdemCen.badElt_idem_central : ∀ (D : D7) (k : Fin 2) (S : Finset (Tup D k)),
    badElt D k S * badElt D k S = badElt D k S ∧ ∀ a, badElt D k S * a = a * badElt D k S := by sorry
