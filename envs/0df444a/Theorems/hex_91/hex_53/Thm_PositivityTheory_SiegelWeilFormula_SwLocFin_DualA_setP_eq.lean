-- Prove2me | Theorems.hex_91.hex_53.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setP_eq
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.setP_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:23:38.20454+00:00
-- url     : https://prove2.me/theorems/9153f558-1974-54af-a524-61764ea4f3ac
-- title:
--   Dual A: set P eq
-- statement:
--   The Dual A construction uses the set P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/PsiVTrPairAddLeft.lean#L170-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/PsiVTrPairAddLeft.lean#L170-L182

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.setP_eq (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (Λ : Set (HermR (Fv F v) σ n)) :
    setP σ J ψ v Λ T =
      gramR (Fv F v) σ J ⁻¹' (Subtype.val '' {S : HermR (Fv F v) σ n | S - T ∈ perpH σ ψ v Λ}) := by sorry
