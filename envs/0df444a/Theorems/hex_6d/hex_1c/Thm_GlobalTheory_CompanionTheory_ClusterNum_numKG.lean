-- Prove2me | Theorems.hex_6d.hex_1c.Thm_GlobalTheory_CompanionTheory_ClusterNum_numKG
-- name    : GlobalTheory.CompanionTheory.ClusterNum.numKG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:30.777637+00:00
-- url     : https://prove2.me/theorems/6d1c6813-a7bb-56da-9af5-7fbc55f4645c
-- title:
--   Cluster Num: num KG
-- statement:
--   The Cluster Num construction uses the num KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NumKG.lean#L16-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NumKG.lean#L16-L196

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_c7.hex_25.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KTypeCount
import Definitions.hex_d7.hex_b6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NumKG
import Theorems.hex_6f.hex_24.Thm_GlobalTheory_CompanionTheory_DSNormLt_abs_sig
import Theorems.hex_c7.hex_e2.Thm_GlobalTheory_CompanionTheory_DSNormLt_pair_eq
import Theorems.hex_b4.hex_b3.Thm_GlobalTheory_CompanionTheory_DSNormLt_sig_anti
import Theorems.hex_c2.hex_b9.Thm_GlobalTheory_CompanionTheory_DSNormLt_sig_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClusterNum
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK
open GlobalTheory.CompanionTheory.DSNormLt (sig sig_anti sig_mul pair_eq abs_sig)
open PI.UpqRep

theorem GlobalTheory.CompanionTheory.ClusterNum.numKG : NumKG := by sorry
