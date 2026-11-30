-- Prove2me | Theorems.hex_5b.hex_71.Thm_GlobalTheory_VolHeckeCheck_isomEmb_inj
-- name    : GlobalTheory.VolHeckeCheck.isomEmb_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:14:05.923446+00:00
-- url     : https://prove2.me/theorems/5b711fe5-1f56-53c1-9624-b28c2bfa885f
-- title:
--   Vol Hecke Check: isom Emb inj
-- statement:
--   The Vol Hecke Check construction uses the isom Emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L67-L74

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCheck.isomEmb_inj (D : D7) (V V' : HSp D) (ι : V'.V →ₗ[D.host.E] V.V) (h : HSpace.IsIsomEmb V' V ι) :
    Function.Injective ι := by sorry
