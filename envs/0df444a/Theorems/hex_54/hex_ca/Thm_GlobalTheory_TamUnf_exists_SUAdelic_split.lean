-- Prove2me | Theorems.hex_54.hex_ca.Thm_GlobalTheory_TamUnf_exists_SUAdelic_split
-- name    : GlobalTheory.TamUnf.exists_SUAdelic_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:54:54.06354+00:00
-- url     : https://prove2.me/theorems/54ca870b-c724-5f8d-80c0-cb09736fb24c
-- title:
--   Tam Unf: exists SUAdelic split
-- statement:
--   The Tam Unf construction uses the exists SUAdelic split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicRealization.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicRealization.lean#L15-L37

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplittingStatement
import Definitions.hex_1c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCmTypeHomeomorphStatement
import Definitions.hex_20.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIsoStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.TamUnf

theorem GlobalTheory.TamUnf.exists_SUAdelic_split : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)),
    (∀ a b, IsCMField.complexConj E (G a b) = G b a) → G.det ≠ 0 →
    (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
    ∃ e : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ ≃ₜ* realSU Ψ G × finSU (IsCMField.complexConj E).toAlgHom Gᵀ,
      ∀ h, (∀ ρ, (((e h).1 : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
          infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1) ∧
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ (e h).2.1 :
          GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
          Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) =
          finMat (IsCMField.complexConj E).toAlgHom Gᵀ h.1 := by sorry
