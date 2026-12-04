-- Prove2me | Theorems.hex_ab.hex_ae.Thm_GlobalTheory_LevRange_prod_card_ne
-- name    : GlobalTheory.LevRange.prod_card_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:35.138413+00:00
-- url     : https://prove2.me/theorems/abaec817-5a4c-5012-b4c6-f7b5a0f0d03d
-- title:
--   Lev Range: prod card ne
-- statement:
--   The Lev Range construction uses the prod card ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RangeLevelIdempotentProductAndCentralProduct.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RangeLevelIdempotentProductAndCentralProduct.lean#L92-L96

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevRange

theorem GlobalTheory.LevRange.prod_card_ne {g N : ℕ} [Fact g.Prime] {ι : Type} [Fintype ι] (L : ι → GlobalTheory.BadShare.Lev g N) :
    (∏ v, (Nat.card {u // (L v).Mem u} : ℂ)⁻¹) ≠ 0 := by sorry
