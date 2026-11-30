-- Prove2me | Theorems.hex_8b.hex_4a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarOriginMarginAffinePullback_affinePullback_margin_pos
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMarginAffinePullback.affinePullback_margin_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:02:42.613916+00:00
-- url     : https://prove2.me/theorems/8b4af226-6283-523c-b1b9-7b12340799bf
-- title:
--   Stable Full Collar Origin Margin Affine Pullback: affine Pullback margin pos
-- statement:
--   The concrete collar has a positive coordinate norm margin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMarginAffinePullback.lean#L47-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMarginAffinePullback.lean#L47-L54

import Definitions.hex_65.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarConstructionAffinePullback
import Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMarginAffinePullback
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableFullCollarOriginMargin
open StableFullCollarConstructionAffinePullback
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMarginAffinePullback.affinePullback_margin_pos
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    0 < (fullCollarOriginMarginData_affinePullback hp F₀ F₁ H A₀ A₁).margin := by sorry
