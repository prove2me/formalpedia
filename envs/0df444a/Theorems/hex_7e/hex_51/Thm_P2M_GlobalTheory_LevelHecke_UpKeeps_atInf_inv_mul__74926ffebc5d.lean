-- Prove2me | Theorems.hex_7e.hex_51.Thm_P2M_GlobalTheory_LevelHecke_UpKeeps_atInf_inv_mul__74926ffebc5d
-- name    : P2M_GlobalTheory_LevelHecke_UpKeeps_atInf_inv_mul__74926ffebc5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:32.589813+00:00
-- url     : https://prove2.me/theorems/7e51fc6b-53a0-5017-a5d9-eb1cf6748874
-- title:
--   P2 M Global Theory Level Hecke Up Keeps at Inf inv mul  74926ffebc5d: P2 M Global Theory Level Hecke Up Keeps at Inf inv mul  74926ffebc5d
-- statement:
--   The P2 M Global Theory Level Hecke Up Keeps at Inf inv mul  74926ffebc5d construction uses the P2 M Global Theory Level Hecke Up Keeps at Inf inv mul  74926ffebc5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardOperatorMemAdelicForms.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardOperatorMemAdelicForms.lean#L21-L25

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_39.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorMemAdelicForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpKeeps
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
variable {ι : Type} [Fintype ι] {n : ℕ} {E : Type} [Field E]

theorem P2M_GlobalTheory_LevelHecke_UpKeeps_atInf_inv_mul__74926ffebc5d (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (τ : ι) :
    atInf emb ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ * atInf emb (γ : Matrix (Fin n) (Fin n) E) τ = 1 := by sorry

alias «GlobalTheory».«LevelHecke».«UpKeeps».«atInf_inv_mul'» := P2M_GlobalTheory_LevelHecke_UpKeeps_atInf_inv_mul__74926ffebc5d
