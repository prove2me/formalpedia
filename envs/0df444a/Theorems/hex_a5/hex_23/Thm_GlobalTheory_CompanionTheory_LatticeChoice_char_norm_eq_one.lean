-- Prove2me | Theorems.hex_a5.hex_23.Thm_GlobalTheory_CompanionTheory_LatticeChoice_char_norm_eq_one
-- name    : GlobalTheory.CompanionTheory.LatticeChoice.char_norm_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:50.071512+00:00
-- url     : https://prove2.me/theorems/a523b1b2-c6a3-5c82-a8f4-b60d6ae64314
-- title:
--   Lattice Choice: char norm eq one
-- statement:
--   The Lattice Choice construction uses the char norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSupportQuadraticExtension.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSupportQuadraticExtension.lean#L48-L60

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeChoice
open scoped Pointwise
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.LatticeChoice.char_norm_eq_one {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1)
    {κ : F} (hκ : κ ≠ 0) {n : ℤ}
    (hn : addCharConductor χ - ord κ ≤ (residueDegree F E : ℤ) * n) {r : E}
    (hr : r ∈ valBall E n) : χ (κ * Algebra.norm F r) = 1 := by sorry
