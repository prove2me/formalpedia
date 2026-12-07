-- Prove2me | Theorems.hex_af.hex_e6.Thm_P2M_GlobalTheory_T_levi_normalizes_unipotent_radical__357ed32955a7
-- name    : P2M_GlobalTheory_T_levi_normalizes_unipotent_radical__357ed32955a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:19:29.840813+00:00
-- url     : https://prove2.me/theorems/afe68b73-c947-512d-82cd-02c6005dfcb5
-- title:
--   P2 M Global Theory T levi normalizes unipotent radical  357ed32955a7: P2 M Global Theory T levi normalizes unipotent radical  357ed32955a7
-- statement:
--   The P2 M Global Theory T levi normalizes unipotent radical  357ed32955a7 construction uses the P2 M Global Theory T levi normalizes unipotent radical  357ed32955a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadicalAltBis.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadicalAltBis.lean#L10-L13

import Mathlib
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnipMem
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_9b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalAltBis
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_levi_normalizes_unipotent_radical__357ed32955a7 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁),
    ∀ (t : (AE F E)ˣ) (a : UA σ X.J), IsLevi (W₁ := X₁) H t 1 a → ∀ n ∈ unip σ X H, a * n * a⁻¹ ∈ unip σ X H := by sorry

alias «GlobalTheory».«T».«levi_normalizes_unipotent_radical'» := P2M_GlobalTheory_T_levi_normalizes_unipotent_radical__357ed32955a7
