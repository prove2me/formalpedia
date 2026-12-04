-- Prove2me | Theorems.hex_4e.hex_8c.Thm_GlobalTheory_HeightCounting_rightCongr_mem_range
-- name    : GlobalTheory.HeightCounting.rightCongr_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:21.286632+00:00
-- url     : https://prove2.me/theorems/4e8cac64-c30b-5d2f-acf4-30bfd496a9de
-- title:
--   Height Counting: right Congr mem range
-- statement:
--   The Height Counting construction uses the right Congr mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L32-L39

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {Qp LL V B : Type} [Field Qp] [Field LL] [Algebra Qp LL] [AddCommGroup V] [Module LL V] [Module Qp V]
  [IsScalarTower Qp LL V] [AddCommGroup B] [Module Qp B]

theorem GlobalTheory.HeightCounting.rightCongr_mem_range (s : B ≃ₗ[Qp] B) (F F' : Submodule Qp B) (h : ∀ b ∈ F, s b ∈ F') {x : V ⊗[Qp] B}
    (hx : x ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V) F.subtype)) :
    rightCongr LL V s x ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V) F'.subtype) := by sorry
