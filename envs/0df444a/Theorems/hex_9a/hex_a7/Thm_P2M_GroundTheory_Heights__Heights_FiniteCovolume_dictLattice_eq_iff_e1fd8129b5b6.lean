-- Prove2me | Theorems.hex_9a.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_eq_iff_e1fd8129b5b6
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_eq_iff_e1fd8129b5b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:01.910262+00:00
-- url     : https://prove2.me/theorems/9aa7a2b7-21ae-5cfe-8b30-cc0a3a45bdd3
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice eq iff e1fd8129b5b6: P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice eq iff e1fd8129b5b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice eq iff e1fd8129b5b6 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice eq iff e1fd8129b5b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L128-L137

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)
variable {b h v}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_eq_iff_e1fd8129b5b6 {d : ℤ} (hd : d ≠ 0) {g g' : unitaryPoints F E (gram h.toSesq v) (FinAdele F)} :
    dictLattice b h v d g = dictLattice b h v d g' ↔ g⁻¹ * g' ∈ coreStabilizer b (gram h.toSesq v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«dictLattice_eq_iff» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_eq_iff_e1fd8129b5b6
