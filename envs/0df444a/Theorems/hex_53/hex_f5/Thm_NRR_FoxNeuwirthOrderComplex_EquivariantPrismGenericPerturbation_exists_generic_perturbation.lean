-- Prove2me | Theorems.hex_53.hex_f5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_exists_generic_perturbation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.exists_generic_perturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:52.121072+00:00
-- url     : https://prove2.me/theorems/53f53771-bdce-5118-94b5-6068368a0b77
-- title:
--   Equivariant Prism Generic Perturbation: exists generic perturbation
-- statement:
--   Apply finite multivariate generic perturbation at the homotopy assignment.  If the unperturbed
--   piecewise-affine interpolation has positive coordinate norm margin `m`, the resulting compatible
--   equivariant assignment has all facet determinants and codimension-two minors nonzero and retains
--   margin `m/2`; hence every local prism simplex satisfies the full affine general-position interface.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L395-L432
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L395-L432

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.exists_generic_perturbation
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    {m : Real} (hm : 0 < m)
    (hmargin : LocalAffineCoordinateNormMargin hp N L
      (homotopyAssignment hp N L H) m) :
    Nonempty (Result hp N L H m) := by sorry
