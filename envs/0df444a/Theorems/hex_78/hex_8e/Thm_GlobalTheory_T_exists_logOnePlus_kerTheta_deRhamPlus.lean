-- Prove2me | Theorems.hex_78.hex_8e.Thm_GlobalTheory_T_exists_logOnePlus_kerTheta_deRhamPlus
-- name    : GlobalTheory.T.exists_logOnePlus_kerTheta_deRhamPlus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:13:57.235535+00:00
-- url     : https://prove2.me/theorems/788e46bf-d416-5cc7-b9a0-b805e691fdb5
-- title:
--   T: exists log One Plus ker Theta de Rham Plus
-- statement:
--   The T construction uses the exists log One Plus ker Theta de Rham Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLogOnePlusKerThetaDeRhamPlusStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLogOnePlusKerThetaDeRhamPlusStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlus
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_logOnePlus_kerTheta_deRhamPlus : ∀ (l : ℕ) [Fact l.Prime] (w : Per.AinfP l), w ∈ Per.kerP l → ∃ u : Per.BdRp l, IsLogP w u := by sorry
