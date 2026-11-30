-- Prove2me | Theorems.hex_a6.hex_96.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrobeniusTwistedRepresentations_mem_ZgoodN_of_param
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.mem_ZgoodN_of_param
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:15.704137+00:00
-- url     : https://prove2.me/theorems/a696d507-094a-5357-b13a-b6b7a1ebd7ed
-- title:
--   Frobenius Twisted Representations: mem Zgood N of param
-- statement:
--   The Frobenius Twisted Representations construction uses the mem Zgood N of param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L59-L63

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.mem_ZgoodN_of_param (A : NAut N) {i : N.Loc} {x : N.X i} {Sig : List (Part A.CG)}
    (hx : HasParamX N A i x Sig) (hg : goodSig N A Sig) : x ∈ ZgoodN N A i := by sorry
