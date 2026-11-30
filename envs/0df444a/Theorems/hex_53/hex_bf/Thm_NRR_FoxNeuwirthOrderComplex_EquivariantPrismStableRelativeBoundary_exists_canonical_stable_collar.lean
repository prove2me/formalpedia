-- Prove2me | Theorems.hex_53.hex_bf.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_exists_canonical_stable_collar
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_canonical_stable_collar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:56.541708+00:00
-- url     : https://prove2.me/theorems/53bfe730-c857-589c-8ab2-852728e55289
-- title:
--   Equivariant Prism Stable Relative Boundary: exists canonical stable collar
-- statement:
--   The existing generic-prism construction produces at least one pair of stable approximations
--   connected by a stable collar for every zero-free equivariant homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarComparison.lean#L135-L144
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarComparison.lean#L135-L144

import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_canonical_stable_collar
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ (A₀ : StableRegularApproximation hp F₀.map)
      (A₁ : StableRegularApproximation hp F₁.map),
      Nonempty (StableCollar hp H A₀ A₁) := by sorry
