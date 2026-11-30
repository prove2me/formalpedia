-- Prove2me | Theorems.hex_88.hex_13.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarOriginMarginAffinePullback_fullCollarOriginMargin_affinePullback
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMarginAffinePullback.fullCollarOriginMargin_affinePullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:02:42.15482+00:00
-- url     : https://prove2.me/theorems/8813fe1b-6ba6-51c0-b1cd-f733a2e496e5
-- title:
--   Stable Full Collar Origin Margin Affine Pullback: full Collar Origin Margin affine Pullback
-- statement:
--   Step 5, specialized to the concrete Step 4 construction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMarginAffinePullback.lean#L36-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMarginAffinePullback.lean#L36-L44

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMarginAffinePullback.fullCollarOriginMargin_affinePullback :
    ∀ {p : Nat} (hp : Nat.Prime p)
      (F₀ F₁ : ZeroFreeMap hp)
      (H : ZeroFreeHomotopy hp F₀ F₁)
      (A₀ : StableRegularApproximation hp F₀.map)
      (A₁ : StableRegularApproximation hp F₁.map),
        Nonempty (FullCollarOriginMarginData hp H A₀ A₁) := by sorry
