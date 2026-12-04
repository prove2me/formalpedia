-- Prove2me | Theorems.hex_6b.hex_09.Thm_GlobalTheory_SmallThetaModules_isIrr_one
-- name    : GlobalTheory.SmallThetaModules.isIrr_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:49:41.821839+00:00
-- url     : https://prove2.me/theorems/6b09a334-a0d0-5fee-a050-fbd50b63f8af
-- title:
--   Small Theta Modules: is Irr one
-- statement:
--   The Small Theta Modules construction uses the is Irr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L291-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L291-L292

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}
open MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SmallThetaModules.isIrr_one (Gp : Type) [Monoid Gp] : IsIrr (1 : Representation ℂ Gp ℂ) := by sorry
