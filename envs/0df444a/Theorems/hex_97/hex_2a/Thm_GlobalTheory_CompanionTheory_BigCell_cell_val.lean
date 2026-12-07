-- Prove2me | Theorems.hex_97.hex_2a.Thm_GlobalTheory_CompanionTheory_BigCell_cell_val
-- name    : GlobalTheory.CompanionTheory.BigCell.cell_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:40.787531+00:00
-- url     : https://prove2.me/theorems/972ab515-50e4-5b32-ad5a-a58e695c747f
-- title:
--   Big Cell: cell val
-- statement:
--   The Big Cell construction uses the cell val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L19-L27

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.BigCell.cell_val (y : Fˣ) (t : F) (r : Fin 2 → F) (hv : r 1 ≠ 0) :
    (dg2 y 1 * w0 * uni2 t * hr r : GL (Fin 2) F).val =
      !![(y : F) * r 0, (y : F) * r 1; -(r 1)⁻¹ - t * r 0, -(t * r 1)] := by sorry
