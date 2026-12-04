-- Prove2me | Theorems.hex_64.hex_68.Thm_GlobalTheory_SmallThetaModules_pureT_mlin
-- name    : GlobalTheory.SmallThetaModules.pureT_mlin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:49:42.876298+00:00
-- url     : https://prove2.me/theorems/6468f79d-deee-5c1d-bd21-c7ec0f2e6dcc
-- title:
--   Small Theta Modules: pure T mlin
-- statement:
--   The Small Theta Modules construction uses the pure T mlin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L57-L65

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
variable {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]

theorem GlobalTheory.SmallThetaModules.pureT_mlin [DecidableEq ι] {s ξ : ∀ i, N i} (h : Restr s ξ) (v : ι) (c : ℂ) (x y : N v) :
    pureT s (Function.update ξ v (c • x + y)) =
      c • pureT s (Function.update ξ v x) + pureT s (Function.update ξ v y) := by sorry
