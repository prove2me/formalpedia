-- Prove2me | Theorems.hex_ce.hex_80.Thm_QEC_Locality_daiLiPhysicalGreedySubdivision_group_atoms_short
-- name    : QEC.Locality.daiLiPhysicalGreedySubdivision_group_atoms_short
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T17:06:44.227457+00:00
-- url     : https://prove2.me/theorems/ce806d55-7b9a-48f1-8951-7e0f0eef4dc1
-- title:
--   Locality: dai Li Physical Greedy Subdivision group atoms short
-- statement:
--   Every physical greedy group retains the physical short-height facts of its atoms.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/OptimalTradeoff/BadSquareSubdivision.lean#L1245-L1259
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/OptimalTradeoff/BadSquareSubdivision.lean#L1245-L1259

import Definitions.hex_a3.hex_97.Def_QEC_Locality_OptimalTradeoff_RecursivePartition
import Definitions.hex_cf.hex_3f.Def_QEC_Locality_OptimalTradeoff_BadSquareSubdivision
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding PauliSymplectic
open Coding.StabilizerCode
open Coding.StabilizerCode.BinaryStabilizerPresentation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ]

theorem QEC.Locality.daiLiPhysicalGreedySubdivision_group_atoms_short
    (P : BinaryStabilizerPresentation (ι := ι) (κ := κ))
    (embedding : UnitSeparatedEmbedding2D ι) (threshold left right : ℝ)
    {ell lower upper : ℝ} {atoms piece : List (ℝ × ℝ)}
    (hAtoms : DaiLiHorizontalAtomization (daiLiGlobalVerticalQubitSupport embedding)
      ell lower upper atoms)
    (d : Nat)
    (hPiece : piece ∈ daiLiPhysicalGreedySubdivision P embedding threshold left right d atoms)
    (atom : ℝ × ℝ) (hAtom : atom ∈ piece) :
    DaiLiShortHeight ell atom.1 atom.2 := by sorry
