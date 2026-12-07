-- Prove2me | Theorems.hex_9e.hex_4e.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrBasic_rational_sign_diag_adelic
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.rational_sign_diag_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:29.391125+00:00
-- url     : https://prove2.me/theorems/9e4e3f53-192c-542c-9c3a-b2e0fe96a8f6
-- title:
--   Tr Basic: rational sign diag adelic
-- statement:
--   The Tr Basic construction uses the rational sign diag adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformProperties.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformProperties.lean#L23-L26

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.rational_sign_diag_adelic : dia dl3 = (dg 1 (-1) 1 : GL (Fin 3) 𝔸[ℚ]) := by sorry
