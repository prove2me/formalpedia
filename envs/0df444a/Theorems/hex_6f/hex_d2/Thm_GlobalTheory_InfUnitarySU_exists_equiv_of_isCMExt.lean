-- Prove2me | Theorems.hex_6f.hex_d2.Thm_GlobalTheory_InfUnitarySU_exists_equiv_of_isCMExt
-- name    : GlobalTheory.InfUnitarySU.exists_equiv_of_isCMExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:00.377624+00:00
-- url     : https://prove2.me/theorems/6fd2631b-d0a1-58db-90ec-960643a629c9
-- title:
--   Inf Unitary SU: exists equiv of is CMExt
-- statement:
--   The Inf Unitary SU construction uses the exists equiv of is CMExt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L66-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L66-L171

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.InfUnitarySU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsCMField E] [Algebra F E]

theorem GlobalTheory.InfUnitarySU.exists_equiv_of_isCMExt {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf F ⊗[F] E →+* ℂ)) (hθ : ∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ))
    (Φ : (Ainf F ⊗[F] E) ≃ₜ (Ψ → ℂ)) (hΦ : ∀ z ρ, Φ z ρ = θ ρ z) :
    ∃ f : ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ Gᵀ).subtype).ker : Subgroup (HA (Ainf F) σ Gᵀ))
        ≃ₜ* realSU Ψ G,
      ∀ g ρ, ((f g : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
        ((HA.mat (Ainf F) σ Gᵀ g.1 : GL (Fin r) (Ainf F ⊗[F] E)) : Matrix (Fin r) (Fin r) (Ainf F ⊗[F] E)).map
          (θ ρ) := by sorry
