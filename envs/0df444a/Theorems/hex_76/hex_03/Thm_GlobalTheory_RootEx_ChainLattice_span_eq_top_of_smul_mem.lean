-- Prove2me | Theorems.hex_76.hex_03.Thm_GlobalTheory_RootEx_ChainLattice_span_eq_top_of_smul_mem
-- name    : GlobalTheory.RootEx.ChainLattice.span_eq_top_of_smul_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:31:26.014535+00:00
-- url     : https://prove2.me/theorems/76030c81-3573-4e9a-b034-e93fa0e3bb20
-- title:
--   Chain Lattice: span eq top of smul mem
-- statement:
--   The Chain Lattice construction uses the span eq top of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsLatticeChainLatAndComap.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsLatticeChainLatAndComap.lean#L25-L36

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_0e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Imports
import Definitions.hex_e0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsAlt
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms GlobalTheory.RootEx.UnfoldShape
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.ChainLattice

theorem GlobalTheory.RootEx.ChainLattice.span_eq_top_of_smul_mem {R K V : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (M : Submodule R V) (h : ∀ v : V, ∃ a : R, a ≠ 0 ∧ a • v ∈ M) :
    Submodule.span K (M : Set V) = ⊤ := by sorry
