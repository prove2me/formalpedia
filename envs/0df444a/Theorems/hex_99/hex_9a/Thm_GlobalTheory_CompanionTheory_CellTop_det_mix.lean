-- Prove2me | Theorems.hex_99.hex_9a.Thm_GlobalTheory_CompanionTheory_CellTop_det_mix
-- name    : GlobalTheory.CompanionTheory.CellTop.det_mix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:17.446163+00:00
-- url     : https://prove2.me/theorems/999afe8d-813d-5e2d-886d-4084c7dfdee6
-- title:
--   Cell Top: det mix
-- statement:
--   The Cell Top construction uses the det mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L25-L30

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.CellTop.det_mix {n : Type*} [Fintype n] [DecidableEq n] (f : R) (hf : f * f = f) (X Y : Matrix n n R) :
    (f • X + (1 - f) • Y).det = f * X.det + (1 - f) * Y.det := by sorry
