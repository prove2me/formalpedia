-- Prove2me | Theorems.hex_69.hex_76.Thm_GlobalTheory_SSListPf_matRep_mulVec
-- name    : GlobalTheory.SSListPf.matRep_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:27:31.016717+00:00
-- url     : https://prove2.me/theorems/69762583-25e1-49a7-8bd0-12a205709fb6
-- title:
--   SSList Pf: mat Rep mul Vec
-- statement:
--   The SSList Pf construction uses the mat Rep mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L48-L52

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem GlobalTheory.SSListPf.matRep_mulVec {V : Type} [AddCommGroup V] [Module K V] {m : ℕ} (ρ : Γ →* Module.End K V)
    (b : Module.Basis (Fin m) K V) (g : Γ) (y : V) :
    ((matRep ρ b g : GL _ _) : Matrix (Fin m) (Fin m) K) *ᵥ b.equivFun y = b.equivFun (ρ g y) := by sorry
