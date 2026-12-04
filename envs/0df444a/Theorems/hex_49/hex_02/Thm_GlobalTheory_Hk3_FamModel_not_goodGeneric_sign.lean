-- Prove2me | Theorems.hex_49.hex_02.Thm_GlobalTheory_Hk3_FamModel_not_goodGeneric_sign
-- name    : GlobalTheory.Hk3.FamModel.not_goodGeneric_sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:32.591185+00:00
-- url     : https://prove2.me/theorems/490207af-882e-5e0e-bf0d-d15353446f38
-- title:
--   Fam Model: not good Generic sign
-- statement:
--   The Fam Model construction uses the not good Generic sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L154-L161

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotGoodGenericSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.FamModel
open Formalism.L2.Col

theorem GlobalTheory.Hk3.FamModel.not_goodGeneric_sign : ¬ GoodGeneric (K := ℚ) (G := ℤˣ) {fun g : ℤˣ => ((g.val : ℤ) : ℚ)} ⊤ 1 := by sorry
