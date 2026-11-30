-- Prove2me | Theorems.hex_d2.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absFin_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:14.831004+00:00
-- url     : https://prove2.me/theorems/d2e6c93f-46b9-5f4e-9e6b-c21afbb1dc16
-- title:
--   Split Linear Model Norm: abs Fin pos
-- statement:
--   The Split Linear Model Norm construction uses the abs Fin pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L53-L54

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin_pos (D : D7) (x : (AE D)ˣ) : 0 < absFin D x := by sorry
