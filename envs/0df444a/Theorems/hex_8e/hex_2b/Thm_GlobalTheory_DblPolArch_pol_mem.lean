-- Prove2me | Theorems.hex_8e.hex_2b.Thm_GlobalTheory_DblPolArch_pol_mem
-- name    : GlobalTheory.DblPolArch.pol_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:03:01.804257+00:00
-- url     : https://prove2.me/theorems/8e2bfc29-a613-5cca-b4d3-40b381baf82a
-- title:
--   Dbl Pol Arch: pol mem
-- statement:
--   The Dbl Pol Arch construction uses the pol mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingLattice.lean#L332-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingLattice.lean#L332-L387

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExist
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedFinprodPureTensorAdelicSchwartz
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGaussianVacuaSpanOfVacuumEquations
import Definitions.hex_f3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLattice
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblPolArch
open scoped Classical
open GlobalTheory.HeisDer GlobalTheory.RealLift GlobalTheory.ThK.PlaneEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {W₂ : Spc F E (d + d)} (M : Model σ X W) (M₂ : Model σ X W₂) {ψ : AddChar (AF F) ℂ}
  (τ : ∀ w : InfinitePlace F, EmbOver E w)
  (e : (((Fin n × Fin d ⊕ Fin n × Fin d) → AF F) → ℂ) →ₗ[ℂ] ((Fin n × Fin (d + d) → AF F) → ℂ))

theorem GlobalTheory.DblPolArch.pol_mem (hσ : IsCMExt F E σ) (hψ : IsStd ψ) (hX : ∀ w, X.θ w * X.θ w = 1) (hW : ∀ w, W.θ w * W.θ w = 1)
    (hθ : ∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w))
    (hmap : ∀ Ψ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d), e Ψ ∈ schA F (Fin n × Fin (d + d)))
    (hadm : ∀ l ∈ (adeleClass F).adm (Fin n × Fin (d + d)), l ∘ₗ e ∈ (adeleClass F).adm (Fin n × Fin d ⊕ Fin n × Fin d))
    (hint : ∀ u, ∀ Ψ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d), e (schr ψ (dblE M.co u) Ψ) = M₂.co.rho ψ u (e Ψ))
    {g : (Fin n × Fin d ⊕ Fin n × Fin d → Af F) → ℂ} (hg : g ∈ SB _)
    {f₁ f₂ : SInf F (Fin n × Fin d)} (h₁ : f₁ ∈ M.Pol ψ τ) (h₂ : f₂ ∈ M.Pol ψ τ) :
    e (pureA F (bx f₁ f₂) g) ∈ algN M₂ ψ τ := by sorry
