-- Prove2me | Theorems.hex_bd.hex_5f.Thm_GlobalTheory_SkewAdCover_continuous_sigR
-- name    : GlobalTheory.SkewAdCover.continuous_sigR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:04:34.945569+00:00
-- url     : https://prove2.me/theorems/bd5f0960-895b-5deb-9151-d0874dfa3f27
-- title:
--   Skew Ad Cover: continuous sig R
-- statement:
--   The Skew Ad Cover construction uses the continuous sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverSkewHermitianAdelicMatricesShrunkCompact.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverSkewHermitianAdelicMatricesShrunkCompact.lean#L36-L46

import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_6d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverSkewHermitianAdelicMatricesShrunkCompact
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_AdelicUnitaryTop_continuous_sigR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SkewAdCover
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SkewAdCover.continuous_sigR (σ : E →ₐ[F] E) : Continuous (sigR (AF F) σ) := by sorry
