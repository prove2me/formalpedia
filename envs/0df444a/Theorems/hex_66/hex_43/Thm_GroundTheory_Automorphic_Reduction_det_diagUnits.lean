-- Prove2me | Theorems.hex_66.hex_43.Thm_GroundTheory_Automorphic_Reduction_det_diagUnits
-- name    : GroundTheory.Automorphic.Reduction.det_diagUnits
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:26:41.603271+00:00
-- url     : https://prove2.me/theorems/6643e1ee-ac9a-5782-ba97-d405ffd9c54c
-- title:
--   Reduction: det diag Units
-- statement:
--   The Reduction construction uses the det diag Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L177-L180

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

theorem GroundTheory.Automorphic.Reduction.det_diagUnits (f : Fin n → IdeleGroup K) :
    AdelicGLn.det K n (diagUnits n f) = ∏ i, f i := by sorry
