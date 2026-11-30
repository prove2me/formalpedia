-- Prove2me | Theorems.hex_75.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_nsmul_ba464c58b5ea
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_nsmul_ba464c58b5ea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:58.894721+00:00
-- url     : https://prove2.me/theorems/754c3bb5-7a10-5849-9298-c5329a0eb716
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume repr repr nsmul ba464c58b5ea: P2 M Ground Theory Heights  Heights Finite Covolume repr repr nsmul ba464c58b5ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume repr repr nsmul ba464c58b5ea construction uses the P2 M Ground Theory Heights  Heights Finite Covolume repr repr nsmul ba464c58b5ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L64-L66

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_nsmul_ba464c58b5ea (n : ℕ) (x : W) (i : ι) (k : κ) :
    b.repr (v.repr (n • x) i) k = n * b.repr (v.repr x i) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«repr_repr_nsmul» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_nsmul_ba464c58b5ea
