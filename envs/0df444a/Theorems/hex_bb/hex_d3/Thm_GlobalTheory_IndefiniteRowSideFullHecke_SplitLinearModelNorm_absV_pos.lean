-- Prove2me | Theorems.hex_bb.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absV_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:07:58.707713+00:00
-- url     : https://prove2.me/theorems/bbd3ec43-e25d-5d45-97a0-405834d72110
-- title:
--   Split Linear Model Norm: abs V pos
-- statement:
--   The Split Linear Model Norm construction uses the abs V pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L16-L22

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV_pos (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (y : (Fv F v)ˣ) :
    0 < absV F v y := by sorry
