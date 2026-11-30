-- Prove2me | Theorems.hex_b8.hex_0d.Thm_GlobalTheory_T_pointDeterminedBySplitComponents_of_baseChange
-- name    : GlobalTheory.T.pointDeterminedBySplitComponents_of_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:49:28.073303+00:00
-- url     : https://prove2.me/theorems/b80d31d5-8b44-5a86-b924-f885ca07e6ed
-- title:
--   T: point Determined By Split Components of base Change
-- statement:
--   The T construction uses the point Determined By Split Components of base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChange
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pointDeterminedBySplitComponents_of_baseChange : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.PtOfLoc N A i := by sorry
