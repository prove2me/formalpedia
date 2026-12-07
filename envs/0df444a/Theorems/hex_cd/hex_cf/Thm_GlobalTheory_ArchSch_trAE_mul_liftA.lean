-- Prove2me | Theorems.hex_cd.hex_cf.Thm_GlobalTheory_ArchSch_trAE_mul_liftA
-- name    : GlobalTheory.ArchSch.trAE_mul_liftA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:12.642906+00:00
-- url     : https://prove2.me/theorems/cdcfcf67-1b6d-5106-ad88-8de873b72f72
-- title:
--   Arch Sch: tr AE mul lift A
-- statement:
--   The Arch Sch construction uses the tr AE mul lift A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrAEMixedNondeg.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrAEMixedNondeg.lean#L56-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.trAE_mul_liftA (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F) (u : AF F)
    (hu : evI F u = 0) : u * liftA F ξ = 0 := by sorry
