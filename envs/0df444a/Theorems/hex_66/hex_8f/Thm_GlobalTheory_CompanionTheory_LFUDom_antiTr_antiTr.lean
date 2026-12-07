-- Prove2me | Theorems.hex_66.hex_8f.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTr_antiTr
-- name    : GlobalTheory.CompanionTheory.LFUDom.antiTr_antiTr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:03.133804+00:00
-- url     : https://prove2.me/theorems/668f80dd-e173-50ff-b624-5dc011fdb96c
-- title:
--   LFUDom: anti Tr anti Tr
-- statement:
--   The LFUDom construction uses the anti Tr anti Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L29-L31

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LFUDom.antiTr_antiTr (A : Matrix (Fin 2) (Fin 2) R) : antiTr (antiTr A) = A := by sorry
