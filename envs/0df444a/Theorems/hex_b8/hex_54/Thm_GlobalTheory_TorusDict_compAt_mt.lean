-- Prove2me | Theorems.hex_b8.hex_54.Thm_GlobalTheory_TorusDict_compAt_mt
-- name    : GlobalTheory.TorusDict.compAt_mt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:08:39.597893+00:00
-- url     : https://prove2.me/theorems/b854d541-d7cc-5c63-ab1e-a5f3109b7f2f
-- title:
--   Torus Dict: comp At mt
-- statement:
--   The Torus Dict construction uses the comp At mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusElementRealComponentsOfFrame.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusElementRealComponentsOfFrame.lean#L15-L21

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_65.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittFrameTorusEqLeviElement
import Definitions.hex_f3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTorusElementRealComponentsOfFrame
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TorusDict
open GlobalTheory.AdelicU

theorem GlobalTheory.TorusDict.compAt_mt {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (a : GA D V) (τ : D.what₂.Tau) :
    Formalism.IndefR.Datum.compAt θ τ (Formalism.L2.Theta.mt V a) =
      GlobalTheory.Orb.archMat D.sp.cm.sig V.gram (embOverOf D τ) (projArch D.sp.cm.sig V.gram (placeOf D τ) a) := by sorry
