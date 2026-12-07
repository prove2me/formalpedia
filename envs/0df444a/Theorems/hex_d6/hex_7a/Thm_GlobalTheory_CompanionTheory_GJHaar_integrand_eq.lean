-- Prove2me | Theorems.hex_d6.hex_7a.Thm_GlobalTheory_CompanionTheory_GJHaar_integrand_eq
-- name    : GlobalTheory.CompanionTheory.GJHaar.integrand_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:10.873817+00:00
-- url     : https://prove2.me/theorems/d67afceb-3a69-5452-ad51-787307ee8522
-- title:
--   GJHaar: integrand eq
-- statement:
--   The GJHaar construction uses the integrand eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L161-L174

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
open Classical

theorem GlobalTheory.CompanionTheory.GJHaar.integrand_eq (f : GL (Fin 2) F → ℝ≥0∞) {r : Fin 2 → F} (h : r 1 ≠ 0) (x y : F) :
    Function.extend ch (rho * f) 0 (ent r (x * r 1) (y / r 1 + x * r 0)) =
      if h' : y = 0 ∨ r 1 = 0 then 0 else
        f (uni2 x * dg2 (Units.mk0 y (fun e => h' (Or.inl e))) 1 * hr r) *
          ENNReal.ofReal ((modulus y : ℝ) ^ (-2 : ℤ)) := by sorry
