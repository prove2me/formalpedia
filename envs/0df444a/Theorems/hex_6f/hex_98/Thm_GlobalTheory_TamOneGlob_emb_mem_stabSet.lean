-- Prove2me | Theorems.hex_6f.hex_98.Thm_GlobalTheory_TamOneGlob_emb_mem_stabSet
-- name    : GlobalTheory.TamOneGlob.emb_mem_stabSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:08:20.003341+00:00
-- url     : https://prove2.me/theorems/6f984e2f-1036-5f58-9bce-77d637922871
-- title:
--   Tam One Glob: emb mem stab Set
-- statement:
--   The Tam One Glob construction uses the emb mem stab Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L87-L93

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TamOneGlob.emb_mem_stabSet {Λ : Submodule (𝓞 E) (Fin n → E)} (hΛ : Λ.FG) (v : HeightOneSpectrum (𝓞 F))
    (x : GLoc σ J v) (hx : x ∈ stabOne σ J Λ v) :
    (⟨emb σ J v x, emb_mem_SUAdelic σ J v x hx.1⟩ : GlobalTheory.Published.SUAdelic σ J) ∈ stabSet σ J Λ := by sorry
