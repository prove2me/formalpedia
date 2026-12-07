-- Prove2me | Theorems.hex_82.hex_ce.Thm_GlobalTheory_SWLit_WittStd_exists_isWittBasis
-- name    : GlobalTheory.SWLit.WittStd.exists_isWittBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:31.504776+00:00
-- url     : https://prove2.me/theorems/82ce3169-9110-59ad-8909-025a8d893a81
-- title:
--   Witt Std: exists is Witt Basis
-- statement:
--   The Witt Std construction uses the exists is Witt Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactFundamentalSet.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactFundamentalSet.lean#L24-L44

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_9a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactFundamentalSet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
open GlobalTheory GlobalTheory.SWLit GlobalTheory.SWLit.WittStd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SWLit.WittStd.exists_isWittBasis (σ : E →ₐ[F] E) (h : IsCMExt F E σ) {n : ℕ} (l : E) (J : Matrix (Fin n) (Fin n) E)
    (hl : l ≠ 0) (hJ : J.det ≠ 0) : ∃ T : GL (Fin (n + n)) E, IsWittBasis σ J l T := by sorry
