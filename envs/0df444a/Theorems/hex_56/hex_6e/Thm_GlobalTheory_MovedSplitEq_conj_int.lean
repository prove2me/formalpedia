-- Prove2me | Theorems.hex_56.hex_6e.Thm_GlobalTheory_MovedSplitEq_conj_int
-- name    : GlobalTheory.MovedSplitEq.conj_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:53:23.835802+00:00
-- url     : https://prove2.me/theorems/566e339a-502f-58ed-9219-c0d11784963c
-- title:
--   Moved Split Eq: conj int
-- statement:
--   The Moved Split Eq construction uses the conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupported.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupported.lean#L26-L48

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_d3.hex_c6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_conj_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem GlobalTheory.MovedSplitEq.conj_int (S : Subring R) (ε : R) (p : ℕ) (hS : ∀ z, ∃ c : ℕ, (p : R) ^ c * (ε * z) ∈ S) (B : GL n R) (g : Matrix n n R)
    (hg : ε • (g - 1) = g - 1) : ∃ c : ℕ, ∀ z : n → R, (∀ i, ((B⁻¹).1 *ᵥ z) i ∈ S) →
      ∀ i, (p : R) ^ c * ((B⁻¹).1 *ᵥ (g *ᵥ z)) i ∈ S := by sorry
