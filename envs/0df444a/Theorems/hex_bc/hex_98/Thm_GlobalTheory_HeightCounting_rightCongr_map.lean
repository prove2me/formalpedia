-- Prove2me | Theorems.hex_bc.hex_98.Thm_GlobalTheory_HeightCounting_rightCongr_map
-- name    : GlobalTheory.HeightCounting.rightCongr_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:26.962829+00:00
-- url     : https://prove2.me/theorems/bc98bd56-e86c-573f-923e-e489d37c6ead
-- title:
--   Height Counting: right Congr map
-- statement:
--   The Height Counting construction uses the right Congr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxUnramifiedSubfieldConjIff.lean#L24-L30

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

theorem GlobalTheory.HeightCounting.rightCongr_map (s : B ≃ₗ[Qp] B) (f : V →ₗ[LL] V) (u u' : B →ₗ[Qp] B) (h : ∀ b, s (u b) = u' (s b))
    (x : V ⊗[Qp] B) :
    rightCongr LL V s (AlgebraTensorModule.map f u x) = AlgebraTensorModule.map f u' (rightCongr LL V s x) := by sorry
