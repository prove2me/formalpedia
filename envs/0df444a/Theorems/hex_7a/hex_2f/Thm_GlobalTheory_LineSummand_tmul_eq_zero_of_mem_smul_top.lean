-- Prove2me | Theorems.hex_7a.hex_2f.Thm_GlobalTheory_LineSummand_tmul_eq_zero_of_mem_smul_top
-- name    : GlobalTheory.LineSummand.tmul_eq_zero_of_mem_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:39.171371+00:00
-- url     : https://prove2.me/theorems/7a2f5d3b-9acc-5daf-bdad-8bd89b19dad1
-- title:
--   Line Summand: tmul eq zero of mem smul top
-- statement:
--   The Line Summand construction uses the tmul eq zero of mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L20-L27

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]

theorem GlobalTheory.LineSummand.tmul_eq_zero_of_mem_smul_top {x : X} (hx : x ∈ (Ideal.span {(p : O)} • ⊤ : Submodule O X)) (c : k) :
    c ⊗ₜ[ℤ] x = 0 := by sorry
