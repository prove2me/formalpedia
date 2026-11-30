-- Prove2me | Theorems.hex_9f.hex_5c.Thm_Ehrhart_BergmanJetLocalGrowth_momentHolomorphicJetMap_apply_eq_iteratedFDeriv
-- name    : Ehrhart.BergmanJetLocalGrowth.momentHolomorphicJetMap_apply_eq_iteratedFDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:09.94113+00:00
-- url     : https://prove2.me/theorems/9f5cd990-1474-4b40-8b5e-680a5e3119ca
-- title:
--   Ehrhart.BergmanJetLocalGrowth.momentHolomorphicJetMap_apply_eq_iteratedFDeriv
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetLocalGrowth
open Set Function Filter MeasureTheory Module Metric Asymptotics
open BergmanMonomials BergmanDiagonalBasisIndependence GlobalBergmanKernelBound AdaptedBergmanBasis
open MomentOptimizer MomentFirstVariation MomentTargetGeodesic MomentRegularity MomentWeakBergman
open BergmanJetBasis MomentWeakGlobalKernel BergmanJetGeodesic BergmanJetProfileBridge
open BergmanJetRealGeodesic JetEnvelopeLocalGrowth LaurentJetMultiplicityBridge
open scoped BigOperators Topology ENNReal InnerProductSpace

theorem Ehrhart.BergmanJetLocalGrowth.momentHolomorphicJetMap_apply_eq_iteratedFDeriv
    {n k : ℕ} (K : CenteredBody n) (hk : 0 < k)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : TorusCharacters.LogSpace n) (j : ℕ)
    (s : momentMonomialSpan K hk F htransport)
    (α : JetCounting.JetIndexLT n j) :
    momentHolomorphicJetMap K hk F htransport p j s α =
      (iteratedFDeriv ℂ (∑ i, α.val i)
        (momentHolomorphicRepresentative K hk F htransport s) p)
          (fun q => Pi.single
            (multiIndexCoordinate α.val q) (1 : ℂ)) := by sorry
