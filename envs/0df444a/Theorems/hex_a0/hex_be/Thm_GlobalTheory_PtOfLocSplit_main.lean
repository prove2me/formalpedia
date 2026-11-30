-- Prove2me | Theorems.hex_a0.hex_be.Thm_GlobalTheory_PtOfLocSplit_main
-- name    : GlobalTheory.PtOfLocSplit.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:11:55.024215+00:00
-- url     : https://prove2.me/theorems/a0be90b7-7687-5bcd-8b50-8ba3b9a28811
-- title:
--   Pt Of Loc Split: main
-- statement:
--   The Pt Of Loc Split construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChange.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChange.lean#L18-L22

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicRepEqOfEqAtAlmostAllSplitPlacesStatement
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PtOfLocSplit

theorem GlobalTheory.PtOfLocSplit.main : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.PtOfLoc N A i := by sorry
