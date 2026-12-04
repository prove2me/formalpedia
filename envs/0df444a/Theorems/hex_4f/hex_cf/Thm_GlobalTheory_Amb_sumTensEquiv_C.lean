-- Prove2me | Theorems.hex_4f.hex_cf.Thm_GlobalTheory_Amb_sumTensEquiv_C
-- name    : GlobalTheory.Amb.sumTensEquiv_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:02.417103+00:00
-- url     : https://prove2.me/theorems/4fcf3ced-a841-50b9-b3df-746c870af377
-- title:
--   Amb: sum Tens Equiv C
-- statement:
--   The Amb construction uses the sum Tens Equiv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L20-L30

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem GlobalTheory.Amb.sumTensEquiv_C (σ τ : Type) (r : k) :
    sumTensEquiv σ τ (MvPolynomial.C r) = algebraMap k (MvPolynomial σ k ⊗[k] MvPolynomial τ k) r := by sorry
