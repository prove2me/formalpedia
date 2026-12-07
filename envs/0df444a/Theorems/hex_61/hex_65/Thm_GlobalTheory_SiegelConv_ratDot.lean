-- Prove2me | Theorems.hex_61.hex_65.Thm_GlobalTheory_SiegelConv_ratDot
-- name    : GlobalTheory.SiegelConv.ratDot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:10.434479+00:00
-- url     : https://prove2.me/theorems/61653a0a-b175-55d9-9d02-27c9239db06a
-- title:
--   Siegel Conv: rat Dot
-- statement:
--   The Siegel Conv construction uses the rat Dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulIncMLagP.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulIncMLagP.lean#L56-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelConv

theorem GlobalTheory.SiegelConv.ratDot {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (u v : κ → F) :
    (fun i => algebraMap F (AF F) (u i)) ⬝ᵥ (fun i => algebraMap F (AF F) (v i)) = algebraMap F (AF F) (u ⬝ᵥ v) := by sorry
