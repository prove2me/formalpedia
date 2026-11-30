-- Prove2me | Theorems.hex_c1.hex_ff.Thm_QEC_Locality_fixedGeneratorNoCrossEdge_sdiff_compl_union_of_outerBoundary_subset
-- name    : QEC.Locality.fixedGeneratorNoCrossEdge_sdiff_compl_union_of_outerBoundary_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:32:41.669201+00:00
-- url     : https://prove2.me/theorems/c1ffc021-4420-4637-b7f1-37f054fb3b2c
-- title:
--   Locality: fixed Generator No Cross Edge sdiff compl union of outer Boundary subset
-- statement:
--   If `T` contains the fixed-generator outer boundary of `U`, the part of `U`
--   outside `T` has no fixed-generator edge to the complement of their union.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/CorrectableRegions/CorrectableRegionClosure.lean#L411-L430
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/CorrectableRegions/CorrectableRegionClosure.lean#L411-L430

import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_77.hex_bf.Def_QEC_Coding_Stabilizer_FixedGeneratorInteraction
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding
open PauliSymplectic
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem QEC.Locality.fixedGeneratorNoCrossEdge_sdiff_compl_union_of_outerBoundary_subset
    {κ : Type v} [Fintype κ]
    (P : StabilizerCode.BinaryStabilizerPresentation (ι := ι) (κ := κ))
    (U T : Finset ι)
    (hBoundary : P.fixedGeneratorOuterBoundary (U : Set ι) ⊆ (T : Set ι)) :
    P.fixedGeneratorNoCrossEdge ((U \ T : Finset ι) : Set ι)
      (((U ∪ T)ᶜ : Finset ι) : Set ι) := by sorry
