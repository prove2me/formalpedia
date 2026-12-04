-- Prove2me | Theorems.hex_bb.hex_f9.Thm_GlobalTheory_CjInv_valuation_equiv
-- name    : GlobalTheory.CjInv.valuation_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:19:23.632934+00:00
-- url     : https://prove2.me/theorems/bbf923fa-fe6e-528f-8b05-911fffd51ed4
-- title:
--   Cj Inv: valuation equiv
-- statement:
--   The Cj Inv construction uses the valuation equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugationInvolutiveValuationPreserving.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugationInvolutiveValuationPreserving.lean#L15-L19

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreserving
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Topology ValuativeRel
open GlobalTheory GlobalTheory.CjInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E}

theorem GlobalTheory.CjInv.valuation_equiv :
    (valuation (w.adicCompletion E)).IsEquiv (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))) := by sorry
