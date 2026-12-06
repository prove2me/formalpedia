-- Prove2me | Theorems.hex_69.hex_5c.Thm_GlobalTheory_ThKTorus_MajCompare_evI_tAd
-- name    : GlobalTheory.ThKTorus.MajCompare.evI_tAd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:21.087654+00:00
-- url     : https://prove2.me/theorems/695cb607-ddf9-51b8-8888-ad18073bca49
-- title:
--   Maj Compare: ev I t Ad
-- statement:
--   The Maj Compare construction uses the ev I t Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L29-L33

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecay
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.MajCompare

theorem GlobalTheory.ThKTorus.MajCompare.evI_tAd (F : Type) [Field F] [NumberField F] (s : ℝ) :
    evI F (tAd F s) = algebraMap ℝ (mixedEmbedding.mixedSpace F) s := by sorry
