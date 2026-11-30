-- Prove2me | Theorems.hex_d7.hex_4d.Thm_GlobalTheory_AdaptedLocalData_card_isCompl
-- name    : GlobalTheory.AdaptedLocalData.card_isCompl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:58.020942+00:00
-- url     : https://prove2.me/theorems/d74d2856-b5ce-5590-8c74-f460fdf9826a
-- title:
--   Adapted Local Data: card is Compl
-- statement:
--   The Adapted Local Data construction uses the card is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetModNeZeroIff.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetModNeZeroIff.lean#L20-L39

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

theorem GlobalTheory.AdaptedLocalData.card_isCompl [Finite k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (R : Submodule k V) :
    Nat.card {U : Submodule k V // IsCompl R U} =
      Nat.card k ^ (finrank k (V ⧸ R) * finrank k R) := by sorry
