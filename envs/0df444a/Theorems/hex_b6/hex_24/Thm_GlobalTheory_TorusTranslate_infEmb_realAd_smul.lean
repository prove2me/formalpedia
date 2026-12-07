-- Prove2me | Theorems.hex_b6.hex_24.Thm_GlobalTheory_TorusTranslate_infEmb_realAd_smul
-- name    : GlobalTheory.TorusTranslate.infEmb_realAd_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:12.871884+00:00
-- url     : https://prove2.me/theorems/b6244bc9-61e3-5499-a8d1-2bbcc9e3166c
-- title:
--   Torus Translate: inf Emb real Ad smul
-- statement:
--   The Torus Translate construction uses the inf Emb real Ad smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementUnitaryMatrixIdentity.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementUnitaryMatrixIdentity.lean#L50-L64

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ce.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementUnitaryMatrixIdentity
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
noncomputable section
open GlobalTheory GlobalTheory.TorusTranslate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TorusTranslate.infEmb_realAd_smul {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (w : InfinitePlace F) (τ : EmbOver E w) (s : ℝ) (x : AE F E) :
    infEmb τ (compInf F E w (realAd F s • x)) = (s : ℂ) * infEmb τ (compInf F E w x) := by sorry
