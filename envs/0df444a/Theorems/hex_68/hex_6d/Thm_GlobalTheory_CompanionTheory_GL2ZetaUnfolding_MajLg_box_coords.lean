-- Prove2me | Theorems.hex_68.hex_6d.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_box_coords
-- name    : GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.box_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:36.471624+00:00
-- url     : https://prove2.me/theorems/686de292-c875-5a08-bb99-a87991ca322a
-- title:
--   Maj Lg: box coords
-- statement:
--   The Maj Lg construction uses the box coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L66-L81

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.box_coords {R : ℝ} (hR : 0 ≤ R) {a' b' : Fˣ} {k : GL (Fin 2) F}
    (hk : k ∈ GLnLocal.integralGL F 2) {x : F} (h : (uni2 x * hI (a', b', k)).val ∈ box2 R) :
    (modulus (b' : F) : ℝ) ≤ R ∧ (modulus ((a' * b' : Fˣ) : F) : ℝ) ≤ R ∧
      (modulus ((b' : F) * x) : ℝ) ≤ R := by sorry
