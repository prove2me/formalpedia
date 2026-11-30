-- Prove2me | Theorems.hex_90.hex_19.Thm_GroundTheory_Automorphic_Reduction_prodEquiv_diagUnits_posIdele_snd
-- name    : GroundTheory.Automorphic.Reduction.prodEquiv_diagUnits_posIdele_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:16.892712+00:00
-- url     : https://prove2.me/theorems/9019bed5-a7e6-56f0-8333-993bbd0b2715
-- title:
--   Reduction: prod Equiv diag Units pos Idele snd
-- statement:
--   The Reduction construction uses the prod Equiv diag Units pos Idele snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/NormDetDiagUnitsPosRealToUnits.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/NormDetDiagUnitsPosRealToUnits.lean#L85-L95

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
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
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.prodEquiv_diagUnits_posIdele_snd (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (AdelicGLn.prodEquiv K n (diagUnits n fun i => posIdele (K := K) (r i) (hr i))).2 = 1 := by sorry
