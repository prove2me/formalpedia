-- Prove2me | Theorems.hex_49.hex_04.Thm_GlobalTheory_RootEx_Supp_bd_fromBlocks
-- name    : GlobalTheory.RootEx.Supp.bd_fromBlocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T19:28:27.870021+00:00
-- url     : https://prove2.me/theorems/49042681-f533-436b-b75c-c6dc41c6e580
-- title:
--   Supp: bd from Blocks
-- statement:
--   The Supp construction uses the bd from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharEqOneOfOpENeZero.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharEqOneOfOpENeZero.lean#L36-L40

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfOpENeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.Supp
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.RootEx.Supp.bd_fromBlocks {ι κ ι' κ' : Type} {γ : ValueGroupWithZero k} {a : Matrix ι κ k} {b : Matrix ι κ' k}
    {c : Matrix ι' κ k} {d : Matrix ι' κ' k} (ha : Bd γ a) (hb : Bd γ b) (hc : Bd γ c) (hd : Bd γ d) :
    Bd γ (fromBlocks a b c d) := by sorry
