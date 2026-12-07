-- Prove2me | Theorems.hex_a8.hex_de.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_left_ti
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV.left_ti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:40:10.623849+00:00
-- url     : https://prove2.me/theorems/a8de2858-75a5-5b77-a2e1-2badef446ff3
-- title:
--   Lift TV: left ti
-- statement:
--   The Lift TV construction uses the left ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLiftArchimedeanSmooth.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLiftArchimedeanSmooth.lean#L70-L74

import Mathlib
import Definitions.hex_21.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverseStatement
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_d2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInvStatement
import Definitions.hex_22.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInvStatement
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInvStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_ca.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLiftArchimedeanSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV.left_ti {φ : G3 → ℂ} (h : IsLeftInvariant φ) : IsLeftInvariant (fun g : G3 => φ (ti g)) := by sorry
