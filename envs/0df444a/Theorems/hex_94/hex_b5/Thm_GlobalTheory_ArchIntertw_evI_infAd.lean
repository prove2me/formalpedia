-- Prove2me | Theorems.hex_94.hex_b5.Thm_GlobalTheory_ArchIntertw_evI_infAd
-- name    : GlobalTheory.ArchIntertw.evI_infAd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:59.748952+00:00
-- url     : https://prove2.me/theorems/94b5e913-ddbb-5933-8ad9-ce07f9c2b2e9
-- title:
--   Arch Intertw: ev I inf Ad
-- statement:
--   The Arch Intertw construction uses the ev I inf Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenContinuousInverse.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenContinuousInverse.lean#L29-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_32.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenContinuousInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchIntertw
open GlobalTheory.AdelicU
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchIntertw.evI_infAd (s : mixedEmbedding.mixedSpace F) : evI F (infAd s) = s := by sorry
