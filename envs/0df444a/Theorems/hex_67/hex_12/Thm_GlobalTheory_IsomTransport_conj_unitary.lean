-- Prove2me | Theorems.hex_67.hex_12.Thm_GlobalTheory_IsomTransport_conj_unitary
-- name    : GlobalTheory.IsomTransport.conj_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:14.340075+00:00
-- url     : https://prove2.me/theorems/6712c158-c2cd-5cf3-9e1b-de7108e023a3
-- title:
--   Isom Transport: conj unitary
-- statement:
--   The Isom Transport construction uses the conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabIffLoc.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabIffLoc.lean#L27-L37

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsomTransport
variable {A : Type} [CommRing A] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem GlobalTheory.IsomTransport.conj_unitary (σ : A →+* A) (φ : Matrix m n A) (ψ : Matrix n m A) (h1 : φ * ψ = 1)
    (J : Matrix n n A) (J' : Matrix m m A) (hJ : Formalism.UG.cT σ φ * J' * φ = J) (g : Matrix n n A)
    (hg : Formalism.UG.cT σ g * J * g = J) :
    Formalism.UG.cT σ (φ * g * ψ) * J' * (φ * g * ψ) = J' := by sorry
