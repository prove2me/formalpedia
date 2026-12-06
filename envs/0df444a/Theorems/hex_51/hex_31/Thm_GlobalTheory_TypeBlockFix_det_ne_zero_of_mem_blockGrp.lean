-- Prove2me | Theorems.hex_51.hex_31.Thm_GlobalTheory_TypeBlockFix_det_ne_zero_of_mem_blockGrp
-- name    : GlobalTheory.TypeBlockFix.det_ne_zero_of_mem_blockGrp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:06:58.632552+00:00
-- url     : https://prove2.me/theorems/5131910f-3da2-5c4a-89c9-011bc3bab832
-- title:
--   Type Block Fix: det ne zero of mem block Grp
-- statement:
--   The Type Block Fix construction uses the det ne zero of mem block Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceCompletionIsoTame.lean#L73-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceCompletionIsoTame.lean#L73-L126

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ValuationLtOneIffNormLtOnePadicCmCompletion
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.TypeBlockFix
open ValuativeRel

theorem GlobalTheory.TypeBlockFix.det_ne_zero_of_mem_blockGrp : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (h : GL (Fin (r + t)) k), h ∈ GlobalTheory.BlockType.blockGrp k r t → (h.val.submatrix (Fin.natAdd r) (Fin.natAdd r)).det ≠ 0 := by sorry
