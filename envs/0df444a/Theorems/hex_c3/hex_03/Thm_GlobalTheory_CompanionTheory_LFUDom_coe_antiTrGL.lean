-- Prove2me | Theorems.hex_c3.hex_03.Thm_GlobalTheory_CompanionTheory_LFUDom_coe_antiTrGL
-- name    : GlobalTheory.CompanionTheory.LFUDom.coe_antiTrGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:03.744943+00:00
-- url     : https://prove2.me/theorems/c3030f7b-0a96-5550-a93d-3e2b296d966d
-- title:
--   LFUDom: coe anti Tr GL
-- statement:
--   The LFUDom construction uses the coe anti Tr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L39-L40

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

theorem GlobalTheory.CompanionTheory.LFUDom.coe_antiTrGL (g : GL (Fin 2) R) :
    (antiTrGL g : Matrix (Fin 2) (Fin 2) R) = antiTr (g : Matrix (Fin 2) (Fin 2) R) := by sorry
