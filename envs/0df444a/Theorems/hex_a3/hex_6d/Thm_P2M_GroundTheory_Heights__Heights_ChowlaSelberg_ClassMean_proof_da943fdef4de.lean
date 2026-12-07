-- Prove2me | Theorems.hex_a3.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_proof_da943fdef4de
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_proof_da943fdef4de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:54.069214+00:00
-- url     : https://prove2.me/theorems/a36d6342-4f59-56fc-8659-8e31dd68423a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean proof da943fdef4de: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean proof da943fdef4de
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean proof da943fdef4de construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean proof da943fdef4de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L145-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L145-L285

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open ClassMean

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_proof_da943fdef4de {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (S : PrimeDiscriminant K) (hKL : KroneckerLimit.Statement) (hCE : ClassEpstein.Statement S)
    (hZF : ZetaFactor.Statement S) (hPT : PhTau.Statement) (hPS : PhScale.Statement) :
    ClassMean.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_proof_da943fdef4de
