-- Prove2me | Theorems.hex_a9.hex_41.Thm_GlobalTheory_AdaptedLocalData_card_sup_eq_top
-- name    : GlobalTheory.AdaptedLocalData.card_sup_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:58.151356+00:00
-- url     : https://prove2.me/theorems/a941c820-2b4f-5fc9-b727-9ed7f2be6b1e
-- title:
--   Adapted Local Data: card sup eq top
-- statement:
--   The Adapted Local Data construction uses the card sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetModNeZeroIff.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetModNeZeroIff.lean#L41-L66

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_HeckeFlatSpecialisation
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation
import Definitions.hex_5b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetModNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical BigOperators
open IsLocalRing Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.AdaptedLocalData
open GlobalTheory.IndefiniteRowSideFullHecke.HeckeFlatSpecialisation
variable {k : Type} [Field k]

theorem GlobalTheory.AdaptedLocalData.card_sup_eq_top [Finite k] (r t : ℕ) (R : Submodule k (Fin (r + t) → k))
    (hR : finrank k R ≤ r) :
    Nat.card {U : Submodule k (Fin (r + t) → k) // finrank k U = t ∧ R ⊔ U = ⊤} =
      if finrank k R = r then Nat.card k ^ (r * t) else 0 := by sorry
