-- Prove2me | Theorems.hex_59.hex_60.Thm_GlobalTheory_Twist_basicOpen_zfun
-- name    : GlobalTheory.Twist.basicOpen_zfun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:44:12.908785+00:00
-- url     : https://prove2.me/theorems/59609bf3-d696-512e-9b85-6488998ecae4
-- title:
--   Twist: basic Open zfun
-- statement:
--   The Twist construction uses the basic Open zfun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsResMEqMulSecOfEqZpowSec.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsResMEqMulSecOfEqZpowSec.lean#L36-L38

import Mathlib
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}

theorem GlobalTheory.Twist.basicOpen_zfun (σ : LB.Sec (lbZPow L m)) (i : L.ι) :
    X.basicOpen (zfun σ i) = L.U i ⊓ Out.nonzeroLocus σ := by sorry
