-- Prove2me | Theorems.hex_6f.hex_88.Thm_GlobalTheory_TrueGeo_ExtOfEmb_isEquiv
-- name    : GlobalTheory.TrueGeo.ExtOfEmb.isEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:39:35.173566+00:00
-- url     : https://prove2.me/theorems/6f888661-6d56-5e83-aee3-4ae3795f2792
-- title:
--   Ext Of Emb: is Equiv
-- statement:
--   The Ext Of Emb construction uses the is Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L81-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L81-L116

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
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.ExtOfEmb.isEquiv (φ : F →+* ℂ_[p]) :
    (NumberField.HeightOneSpectrum.adicAbv F (place φ)).IsEquiv (normAbv φ) := by sorry
