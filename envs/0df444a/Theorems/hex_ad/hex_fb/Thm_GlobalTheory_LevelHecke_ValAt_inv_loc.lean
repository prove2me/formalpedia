-- Prove2me | Theorems.hex_ad.hex_fb.Thm_GlobalTheory_LevelHecke_ValAt_inv_loc
-- name    : GlobalTheory.LevelHecke.ValAt.inv_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:23:22.340846+00:00
-- url     : https://prove2.me/theorems/adfbc5d1-edbb-54c3-a7b8-ebe2287979e0
-- title:
--   Val At: inv loc
-- statement:
--   The Val At construction uses the inv loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicFormValuesNearPointSpec.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicFormValuesNearPointSpec.lean#L21-L33

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.ValAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.LevelHecke.ValAt.inv_loc {ι : Type} [Fintype ι] (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (hb : v ∉ bad) (g) (hg : g ∈ AdFun S emb) (x κ : GA σ J) (hκ : AtV v κ)
    (hU : bc (prV (E := E) v) κ.1 ∈ S.Uloc v) : g (x * κ) = g x := by sorry
