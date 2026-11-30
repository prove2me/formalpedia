-- Prove2me | Theorems.hex_c5.hex_d9.Thm_FourierJacobi_Analysis_haarLatticeCell_real_mass
-- name    : FourierJacobi.Analysis.haarLatticeCell_real_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:36:09.326282+00:00
-- url     : https://prove2.me/theorems/c5d9e08b-f22f-5e0f-8888-42b0d6d09704
-- title:
--   Analysis: haar Lattice Cell real mass
-- statement:
--   Every actual lattice cell has the expected source-normalized real volume.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarCellMass.lean#L73-L102
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarCellMass.lean#L73-L102

import Definitions.hex_c0.hex_b0.Def_FourierJacobi_Analysis_HaarLatticePartition
import Definitions.hex_7e.hex_33.Def_FourierJacobi_Measure_JointCollision
import Definitions.hex_e6.hex_40.Def_FourierJacobi_Analysis_HaarCellMass
set_option autoImplicit false
noncomputable section
open MeasureTheory
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Measure FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Analysis.haarCellMass_t2Space
attribute [local instance] FourierJacobi.Analysis.haarCellMass_secondCountable
attribute [local instance] FourierJacobi.Analysis.haarCellMass_unitsBorel
attribute [local instance] FourierJacobi.Analysis.haarCellMass_additiveSigmaFinite

theorem FourierJacobi.Analysis.haarLatticeCell_real_mass (r : ℤ) (z : K) (hz : CentralRepresentative K r z)
    (i : LatticeIndex) :
    (paperCoreMeasure K).real (haarLatticeCell K r z i) =
      (1 - (residueCardinality K : ℝ)⁻¹) ^ 3 *
        ((residueCardinality K : ℝ) ^ (-i.2.1) *
          (residueCardinality K : ℝ) ^ (-i.2.2.1)) *
            haarCellWeight K r i.2.1 i.2.2.1 i.2.2.2 := by sorry
