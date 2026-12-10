-- Prove2me | Theorems.hex_8a.hex_36.Thm_Formalism_L2_Ker_phiQ_law
-- name    : Formalism.L2.Ker.phiQ_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:41:50.125503+00:00
-- url     : https://prove2.me/theorems/8a36c83d-23cc-5caf-99a0-6e2c8f88bdb3
-- title:
--   Ker: phi Q law
-- statement:
--   The Ker construction uses the phi Q law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L293-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L293-L315

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {P} {K : Type} [Field K]

theorem Formalism.L2.Ker.phiQ_law {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    (k₀ r c' n' n : ℕ) (hc' : c' = 0) (hn' : r ≤ n') (hn : r ≤ n)
    {f : Sp E n' ≃ₗ[E] Sp E n'} (hf : f ∈ GLint E n' P) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ GLint E n P)
    (A Ai : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) (Bi : Matrix (Fin n') (Fin n') (𝓞 E ⧸ P.asIdeal))
    (hA : ∀ v ∈ stdAt E n P, redV P (g v) = A.mulVec (redV P v))
    (lA : LLz r A) (lAi : LLz r Ai) (lB : LLz r (redMQ P f.toLinearMap)) (lBi : LLz r Bi) (h1 : Ai * A = 1) (h2 : redMQ P f.toLinearMap * Bi = 1)
    (y : HomE E n' n) :
    LocE.PhiQ q ξ k₀ r c' n' 0 n (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) =
      xiZ ξ (A.submatrix (Fin.castLE hn) (Fin.castLE hn)).det *
        xiZ ξ ((redMQ P f.toLinearMap).submatrix (Fin.castLE hn') (Fin.castLE hn')).det *
        LocE.PhiQ q ξ k₀ r c' n' 0 n (y ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) := by sorry
