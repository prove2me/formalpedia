-- Prove2me | Theorems.hex_b5.hex_8a.Thm_GroundTheory_Automorphic_Reduction_ratVec_single_one
-- name    : GroundTheory.Automorphic.Reduction.ratVec_single_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:04.269208+00:00
-- url     : https://prove2.me/theorems/b58a5ac4-9627-5358-b116-466f768e2ce9
-- title:
--   Reduction: rat Vec single one
-- statement:
--   The Reduction construction uses the rat Vec single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L128-L133

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.ratVec_single_one (j : Fin n) :
    ratVec (Pi.single j (1 : K)) = (Pi.single j (1 : 𝔸[K]) : Fin n → 𝔸[K]) := by sorry
