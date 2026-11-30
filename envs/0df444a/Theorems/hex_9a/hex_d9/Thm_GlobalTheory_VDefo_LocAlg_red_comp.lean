-- Prove2me | Theorems.hex_9a.hex_d9.Thm_GlobalTheory_VDefo_LocAlg_red_comp
-- name    : GlobalTheory.VDefo.LocAlg.red_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:27.0188+00:00
-- url     : https://prove2.me/theorems/9ad9e5e8-6cd8-5174-9195-097f6947e514
-- title:
--   Loc Alg: red comp
-- statement:
--   The Loc Alg construction uses the red comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TruncQuotSymmTruncTensor.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TruncQuotSymmTruncTensor.lean#L67-L84

import Mathlib
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LubinTateDeformation
import Definitions.hex_73.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TruncQuotSymmTruncTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.VDefo
open GlobalTheory.VDiv GlobalTheory.PDiv
variable (O Or : Type) [CommRing O] [CommRing Or] [IsLocalRing Or] [Algebra O Or]
attribute [instance] LocAlg.ring LocAlg.isLocalRing LocAlg.algOr LocAlg.algO LocAlg.tower
  LocAlg.isLocalHom
open GlobalTheory.VDefo.LocAlg
variable {O Or}

theorem GlobalTheory.VDefo.LocAlg.red_comp {A B : LocAlg O Or} (f : A ⟶ B) (a : A.A) : B.red (f.f a) = A.red a := by sorry
