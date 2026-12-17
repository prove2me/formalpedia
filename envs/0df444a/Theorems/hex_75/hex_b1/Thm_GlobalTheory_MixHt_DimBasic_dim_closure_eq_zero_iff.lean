-- Prove2me | Theorems.hex_75.hex_b1.Thm_GlobalTheory_MixHt_DimBasic_dim_closure_eq_zero_iff
-- name    : GlobalTheory.MixHt.DimBasic.dim_closure_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:32.82114+00:00
-- url     : https://prove2.me/theorems/75b1ef89-4284-50f3-9cf4-dd849952cea4
-- title:
--   Dim Basic: dim closure eq zero iff
-- statement:
--   The Dim Basic construction uses the dim closure eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPointClosureDimBasicProjArithAmbient.lean#L23-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPointClosureDimBasicProjArithAmbient.lean#L23-L53

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbient
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.MixHt GlobalTheory.MixHt.DimBasic

theorem GlobalTheory.MixHt.DimBasic.dim_closure_eq_zero_iff {T : Type*} [TopologicalSpace T] [T0Space T] (x : T) :
    topologicalKrullDim (closure ({x} : Set T)) = 0 ↔ IsClosed ({x} : Set T) := by sorry
