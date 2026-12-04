-- Prove2me | Theorems.hex_7a.hex_a9.Thm_GlobalTheory_IdNF_idNF_spec
-- name    : GlobalTheory.IdNF.idNF_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:40:05.421875+00:00
-- url     : https://prove2.me/theorems/7aa9c012-f799-5673-8ed5-73246fe2bdcf
-- title:
--   Id NF: id NF spec
-- statement:
--   The Id NF construction uses the id NF spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L126-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L126-L309

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {n : ℕ}

theorem GlobalTheory.IdNF.idNF_spec (F : Formalism.MainNotions.S.FlagG S r (n : E)) (hT : ((n : ℕ) : E) ≠ 0) (𝔡 : Ideal (𝓞 E)) (h𝔡 : 𝔡 ≠ ⊥)
    (h𝔡s : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : E) = star (x : E))
    (hP : Formalism.MainNotions.LatticeGluingRadicals.PosX (⟨F, F.z⟩ : Formalism.MainNotions.S.Lat.LFlag S r (n : E)))
    (f : Fin r → S.V) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hfe : ∀ a b, S.hT (f a) (F.e b) = if a = b then 1 else 0)
    (Λ L : Submodule (𝓞 E) S.V) (hLe : ∀ x ∈ L, ∀ a, S.hT (F.e a) x = 0)
    (hLf : ∀ x ∈ L, ∀ a, S.hT (f a) x = 0) (hz : F.z ∈ L)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan (aaF 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaF 𝔡 a)⁻¹) f)
    (hlat : Submodule.IsLattice E Λ) (huni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hprim : ∀ c : E, c • F.z ∈ Formalism.MainNotions.S.Lat.Lsub Λ (⟨F, F.z⟩ : Formalism.MainNotions.S.Lat.LFlag S r (n : E)) →
      ∃ o : 𝓞 E, (o : E) = c) (g : ℕ) :
    (idNF F hT 𝔡 h𝔡 h𝔡s hP f hff hfe (fun a => hLf _ hz a)).IsTerm g Λ ∧
      (idNF F hT 𝔡 h𝔡 h𝔡s hP f hff hfe (fun a => hLf _ hz a)).Ref
        (GlobalTheory.HermLat.latL (GlobalTheory.TypeAsm.frF F hT) (GlobalTheory.TypeAsm.frF F hT) Λ) = Λ := by sorry
