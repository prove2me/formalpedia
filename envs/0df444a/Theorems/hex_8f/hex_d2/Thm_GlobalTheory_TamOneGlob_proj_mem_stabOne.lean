-- Prove2me | Theorems.hex_8f.hex_d2.Thm_GlobalTheory_TamOneGlob_proj_mem_stabOne
-- name    : GlobalTheory.TamOneGlob.proj_mem_stabOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:24.842596+00:00
-- url     : https://prove2.me/theorems/8fd26cca-ef1a-55bc-8e63-d9d35622dccc
-- title:
--   Tam One Glob: proj mem stab One
-- statement:
--   The Tam One Glob construction uses the proj mem stab One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L68-L74

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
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

theorem GlobalTheory.TamOneGlob.proj_mem_stabOne {Λ : Submodule (𝓞 E) (Fin n → E)} (hΛ : Λ.FG) (v : HeightOneSpectrum (𝓞 F))
    (a : stabSet σ J Λ) : proj σ J v a.1.1 ∈ stabOne σ J Λ v := by sorry
