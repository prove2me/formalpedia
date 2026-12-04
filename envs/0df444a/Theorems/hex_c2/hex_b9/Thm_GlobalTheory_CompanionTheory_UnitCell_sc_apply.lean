-- Prove2me | Theorems.hex_c2.hex_b9.Thm_GlobalTheory_CompanionTheory_UnitCell_sc_apply
-- name    : GlobalTheory.CompanionTheory.UnitCell.sc_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:02:42.497965+00:00
-- url     : https://prove2.me/theorems/c2b9f634-1156-5ba9-9009-fcab71f734d6
-- title:
--   Unit Cell: sc apply
-- statement:
--   The Unit Cell construction uses the sc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianFields.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianFields.lean#L39-L39

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_90.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU PositivityTheory.Rg.Rsw.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitCell
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.UnitCell.sc_apply {R : Type} [CommRing R] (r : Rˣ) : (sc r).1 0 0 = r := by sorry
