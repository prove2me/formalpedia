-- Prove2me | Theorems.hex_a1.hex_dc.Thm_GlobalTheory_PtOfLocSplit_eventually_splitOut
-- name    : GlobalTheory.PtOfLocSplit.eventually_splitOut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:54.021462+00:00
-- url     : https://prove2.me/theorems/a1dcdce8-6954-51c9-9bd2-7bf5933fb9df
-- title:
--   Pt Of Loc Split: eventually split Out
-- statement:
--   The Pt Of Loc Split construction uses the eventually split Out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChange.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDeterminedBySplitComponentsOfBaseChange.lean#L8-L16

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

theorem GlobalTheory.PtOfLocSplit.eventually_splitOut {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc) :
    ∀ᶠ w in Filter.cofinite, IsSplitPl H w → SplitOut N i w := by sorry
