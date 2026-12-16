-- Prove2me | Theorems.hex_8f.hex_3d.Thm_GlobalTheory_TrueGeo_ExtOfEmb_powAbv_apply
-- name    : GlobalTheory.TrueGeo.ExtOfEmb.powAbv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:40:50.616894+00:00
-- url     : https://prove2.me/theorems/8f3d76f9-aadb-5ccb-b397-8054a884e6b5
-- title:
--   Ext Of Emb: pow Abv apply
-- statement:
--   The Ext Of Emb construction uses the pow Abv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L141-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L141-L141

import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ExtOfEmb
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K]

theorem GlobalTheory.TrueGeo.ExtOfEmb.powAbv_apply (ι : K →+* ℂ_[p]) (c : ℝ) (hc : 0 < c) (x : K) : powAbv ι c hc x = ‖ι x‖ ^ c := by sorry
