-- Prove2me | Theorems.hex_d8.hex_37.Thm_GlobalTheory_InducedPBW_Symbol_prodU_cons
-- name    : GlobalTheory.InducedPBW.Symbol.prodU_cons
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:08:31.087912+00:00
-- url     : https://prove2.me/theorems/d837d5f6-9f8c-5abe-9792-e6ad13e3268f
-- title:
--   Symbol: prod U cons
-- statement:
--   The Symbol construction uses the prod U cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdXEqMonomial.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdXEqMonomial.lean#L16-L17

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Symbol
variable {p q : ℕ}

theorem GlobalTheory.InducedPBW.Symbol.prodU_cons (x : Mat p q) (l : List (Mat p q)) : prodU (x :: l) = ugι p q x * prodU l := by sorry
