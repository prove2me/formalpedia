-- Prove2me | Theorems.hex_b6.hex_73.Thm_GlobalTheory_CompanionTheory_HAbsC_weyl_diag_eq_smul_diag_weyl
-- name    : GlobalTheory.CompanionTheory.HAbsC.weyl_diag_eq_smul_diag_weyl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:19.803234+00:00
-- url     : https://prove2.me/theorems/b673663c-c26f-5518-a7b3-62e8fd5ebabc
-- title:
--   HAbs C: weyl diag eq smul diag weyl
-- statement:
--   The HAbs C construction uses the weyl diag eq smul diag weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L79-L84

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC

theorem GlobalTheory.CompanionTheory.HAbsC.weyl_diag_eq_smul_diag_weyl (v : ℂ) (hv : v ≠ 0) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    w2 * d2 (-1 / v) * H = (-1 / v) • (d2 (-v) * (w2 * H)) := by sorry
