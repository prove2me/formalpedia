-- Prove2me | Theorems.hex_94.hex_9b.Thm_GlobalTheory_TwSys_Test_exists_isCoord
-- name    : GlobalTheory.TwSys.Test.exists_isCoord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:23.190907+00:00
-- url     : https://prove2.me/theorems/949b5310-2859-5ad0-a82f-fcdd9e6d3743
-- title:
--   Test: exists is Coord
-- statement:
--   The Test construction uses the exists is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L61-L75

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.Test
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
open Classical

theorem GlobalTheory.TwSys.Test.exists_isCoord (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (M : ℕ) : ∃ d, IsCoord Y i M d := by sorry
