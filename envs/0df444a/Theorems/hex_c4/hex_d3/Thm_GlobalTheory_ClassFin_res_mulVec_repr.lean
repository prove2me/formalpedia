-- Prove2me | Theorems.hex_c4.hex_d3.Thm_GlobalTheory_ClassFin_res_mulVec_repr
-- name    : GlobalTheory.ClassFin.res_mulVec_repr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:30.952226+00:00
-- url     : https://prove2.me/theorems/c4d3399d-8d9f-4d3d-946c-fc33fcf4d283
-- title:
--   Class Fin: res mul Vec repr
-- statement:
--   The Class Fin construction uses the res mul Vec repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RestrictScalarsMatrixOfBasisHomInjectiveIsUnit.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RestrictScalarsMatrixOfBasisHomInjectiveIsUnit.lean#L8-L16

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.res_mulVec_repr {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
    [Fintype κ] (b : Module.Basis β R A) (g : Matrix κ κ A) (v : κ → A) :
    res b g *ᵥ (fun p : κ × β => b.repr (v p.1) p.2) = fun p : κ × β => b.repr ((g *ᵥ v) p.1) p.2 := by sorry
