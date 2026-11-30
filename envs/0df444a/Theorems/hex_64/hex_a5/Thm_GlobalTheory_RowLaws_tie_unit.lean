-- Prove2me | Theorems.hex_64.hex_a5.Thm_GlobalTheory_RowLaws_tie_unit
-- name    : GlobalTheory.RowLaws.tie_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:18.116415+00:00
-- url     : https://prove2.me/theorems/64a591be-194c-4de5-ae72-d857a4b25b87
-- title:
--   Row Laws: tie unit
-- statement:
--   The Row Laws construction uses the tie unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalParameterLawsOfWeilDeligneIdentification.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalParameterLawsOfWeilDeligneIdentification.lean#L14-L20

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_3b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRightStatement
import Definitions.hex_d4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharCompatibilitiesStatement
import Definitions.hex_ec.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterTensorOneDimInjectiveStatement
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RowLaws
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.RowLaws.tie_unit (T : WDTie N A) (w : PlE H) :
    (T.e w (A.lpUnr w {1})).unr ∧ (T.e w (A.lpUnr w {1})).lpDim = 1 ∧
      (T.e w (A.lpUnr w {1})).frobEig = {1} := by sorry
