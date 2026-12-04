-- Prove2me | Theorems.hex_6a.hex_6c.Thm_GlobalTheory_RowTie_Model_not_isobaricRigid
-- name    : GlobalTheory.RowTie.Model.not_isobaricRigid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:13.599759+00:00
-- url     : https://prove2.me/theorems/6a6c27c9-8c96-5300-8204-31c3df73bb91
-- title:
--   Model: not isobaric Rigid
-- statement:
--   The Model construction uses the not isobaric Rigid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L295-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L295-L302

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.RowTie.Model.not_isobaricRigid {a : ℕ} (ha : 1 ≤ a) (π π' : A.CG a) {s : ℝ} (hs : s ≠ 0)
    (h : ∀ w, A.locG π' w = A.lpTw (A.locG π w) s) : ¬ IsobaricRigid N A := by sorry
