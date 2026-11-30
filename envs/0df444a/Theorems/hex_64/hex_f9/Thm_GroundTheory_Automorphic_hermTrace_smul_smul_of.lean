-- Prove2me | Theorems.hex_64.hex_f9.Thm_GroundTheory_Automorphic_hermTrace_smul_smul_of
-- name    : GroundTheory.Automorphic.hermTrace_smul_smul_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:19.859935+00:00
-- url     : https://prove2.me/theorems/64f9653c-8ce2-5a7b-9498-700f75d05864
-- title:
--   Automorphic: herm Trace smul smul of
-- statement:
--   The Automorphic construction uses the herm Trace smul smul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L464-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L464-L468

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
omit [NumberField K] [DecidableEq ι]

theorem GroundTheory.Automorphic.hermTrace_smul_smul_of {z : K ⊗[K] E} {n : K}
    (hz : conjBase K E K z * z = algebraMap K (K ⊗[K] E) n) (x : ι → K ⊗[K] E) :
    hermTrace K H K (z • x) (z • x) = n * hermTrace K H K x x := by sorry
