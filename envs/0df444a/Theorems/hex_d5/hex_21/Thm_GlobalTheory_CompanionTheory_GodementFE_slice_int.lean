-- Prove2me | Theorems.hex_d5.hex_21.Thm_GlobalTheory_CompanionTheory_GodementFE_slice_int
-- name    : GlobalTheory.CompanionTheory.GodementFE.slice_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:32.174484+00:00
-- url     : https://prove2.me/theorems/d521bbd9-d942-53cd-9122-1b89e68b938e
-- title:
--   Godement FE: slice int
-- statement:
--   The Godement FE construction uses the slice int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L321-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L321-L326

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.slice_int (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x : ℂ) : Integrable fun u : ℂ => f ![x, u] := by sorry
