-- Prove2me | Theorems.hex_91.hex_1c.Thm_GlobalTheory_ParHeckeSource_isIntM_inv
-- name    : GlobalTheory.ParHeckeSource.isIntM_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:53:08.006596+00:00
-- url     : https://prove2.me/theorems/911c90d5-70ee-5337-a4c7-9ef4a5d89e4b
-- title:
--   Par Hecke Source: is Int M inv
-- statement:
--   The Par Hecke Source construction uses the is Int M inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L46-L55

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.ParHeckeSource.isIntM_inv {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n k} (hM : IsIntM M)
    (hd : valuation k M.det = 1) : IsIntM M⁻¹ := by sorry
