-- Prove2me | Theorems.hex_b4.hex_77.Thm_GlobalTheory_CompanionTheory_BochIw_continuous_diag_torus_pair
-- name    : GlobalTheory.CompanionTheory.BochIw.continuous_diag_torus_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:35.112656+00:00
-- url     : https://prove2.me/theorems/b47735bb-e0a8-52a0-b992-86602814840c
-- title:
--   Boch Iw: continuous diag torus pair
-- statement:
--   The Boch Iw construction uses the continuous diag torus pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaPullback.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaPullback.lean#L16-L32

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BochIw
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.BochIw.continuous_diag_torus_pair : Continuous (fun q : Fˣ × Fˣ => (dg2 q.1 q.2 : GL (Fin 2) F)) := by sorry
