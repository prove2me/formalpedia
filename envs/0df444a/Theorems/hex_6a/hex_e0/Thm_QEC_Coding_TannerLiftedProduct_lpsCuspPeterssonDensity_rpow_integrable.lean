-- Prove2me | Theorems.hex_6a.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_lpsCuspPeterssonDensity_rpow_integrable
-- name    : QEC.Coding.TannerLiftedProduct.lpsCuspPeterssonDensity_rpow_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:22:19.920368+00:00
-- url     : https://prove2.me/theorems/6ae08a5e-1c97-4ce9-a61e-d96d76735a81
-- title:
--   Tanner Lifted Product: lps Cusp Petersson Density rpow integrable
-- statement:
--   Every real height power times the actual square density is integrable on the fundamental domain.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSCuspPeterssonTrace.lean#L391-L405
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSCuspPeterssonTrace.lean#L391-L405

import Definitions.hex_0c.hex_c3.Def_QEC_Coding_ExpanderCodes_LPSPeterssonMeasure
import Mathlib.Data.Finset.Lattice.Fold
import Definitions.hex_02.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonTrace
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Asymptotics Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ComplexConjugate
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsCuspPeterssonDensity_rpow_integrable (N : ℕ) [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (s : ℝ) : IntegrableOn (fun τ => lpsCuspPeterssonDensity N f τ*τ.im^s) ModularGroup.fd := by sorry
