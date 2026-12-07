-- Prove2me | Theorems.hex_85.hex_b8.Thm_GlobalTheory_DblHerm_exists_isHerm_dbl
-- name    : GlobalTheory.DblHerm.exists_isHerm_dbl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:17.183854+00:00
-- url     : https://prove2.me/theorems/85b86f7c-d416-5b0a-ade1-d4b2300f962a
-- title:
--   Dbl Herm: exists is Herm dbl
-- statement:
--   The Dbl Herm construction uses the exists is Herm dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledHermitianSpaceSignature.lean#L14-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledHermitianSpaceSignature.lean#L14-L64

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_5e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSetting
import Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignature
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory.ThK.DblKer GlobalTheory.DblWeilCoord
noncomputable section
open GlobalTheory GlobalTheory.DblHerm

theorem GlobalTheory.DblHerm.exists_isHerm_dbl : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' →
    ∀ X₂ : Spc F E (n + n), X₂.J = dblGram finSumFinEquiv X.J → X₂.L = sumLat finSumFinEquiv X.L X.L →
    (∀ w, X₂.θ w = blkMat finSumFinEquiv (X.θ w) (-X.θ w)) →
    ∃ bas, (Spc.mk X₂.J X₂.L X₂.θ bas).IsHerm σ B (r + s') (s' + r) := by sorry
