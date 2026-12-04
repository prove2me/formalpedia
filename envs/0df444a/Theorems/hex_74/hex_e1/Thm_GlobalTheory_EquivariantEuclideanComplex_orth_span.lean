-- Prove2me | Theorems.hex_74.hex_e1.Thm_GlobalTheory_EquivariantEuclideanComplex_orth_span
-- name    : GlobalTheory.EquivariantEuclideanComplex.orth_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:44:30.954488+00:00
-- url     : https://prove2.me/theorems/74e10a48-c4d8-5ff7-9333-6f4eaaef3a44
-- title:
--   Equivariant Euclidean Complex: orth span
-- statement:
--   The Equivariant Euclidean Complex construction uses the orth span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L60-L67

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalTransitionKernel
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.EquivariantEuclideanComplex
open Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Cx GlobalTheory.IndefiniteRowSideFullHecke.RationalTransitionKernel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J}
variable (X : CxData F.amb) {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool)
  (P : Subgroup G) (ψ : P →* Kˣ)

theorem GlobalTheory.EquivariantEuclideanComplex.orth_span {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {S : Set A} {f : A}
    (hf : ∀ p ∈ S, ⟪p, f⟫_ℂ = 0) : ∀ p ∈ Submodule.span ℂ S, ⟪p, f⟫_ℂ = 0 := by sorry
