-- Prove2me | Theorems.hex_d4.hex_c8.Thm_GlobalTheory_CompanionTheory_LocAssembly_assembly
-- name    : GlobalTheory.CompanionTheory.LocAssembly.assembly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:24:34.453367+00:00
-- url     : https://prove2.me/theorems/d4c8a81c-8fdf-5c9f-b8f7-0ddf0342f783
-- title:
--   Loc Assembly: assembly
-- statement:
--   The Loc Assembly construction uses the assembly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DvdOfPhiEqZero.lean#L221-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DvdOfPhiEqZero.lean#L221-L344

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {k : Type} [CommRing k] [Algebra (maximalRealSubfield E) k]
  {K : Type} [Field K] [Algebra E K]

theorem GlobalTheory.CompanionTheory.LocAssembly.assembly (j : K ≃+* k ⊗[maximalRealSubfield E] E) (hj1 : ∀ e : E, j (algebraMap E K e) = (1 : k) ⊗ₜ e)
    (cK : K →+* K)
    (hj2 : ∀ x, j (cK x) = Algebra.TensorProduct.map (AlgHom.id (maximalRealSubfield E) k)
      ((IsCMField.complexConj E : E ≃ₐ[maximalRealSubfield E] E) : E →ₐ[maximalRealSubfield E] E) (j x))
    {n : ℕ} (γ₀ : GL (Fin n) E) (hell : γ₀.val.charpoly ∈ Ell E n) (H₀ : Matrix (Fin n) (Fin n) E)
    (hinv : cT (IsCMField.complexConj E).toRingEquiv.toRingHom γ₀.val * H₀ * γ₀.val = H₀)
    (m : K[X]) (t : E[X])
    (hz : ∀ (r : ℕ) (Q : SelfRecip E r), Q.1 ∣ γ₀.val.charpoly →
      ∃ z : (k ⊗[maximalRealSubfield E] Fld Q)ˣ,
        phi j Q m * ((z : k ⊗[maximalRealSubfield E] Fld Q) * involBase Q k (z : k ⊗[maximalRealSubfield E] Fld Q)) =
          phi j Q (t.map (algebraMap E K))) :
    ∃ c : GL (Fin n) K, c.val * (γ₀.val.map (algebraMap E K)) = (γ₀.val.map (algebraMap E K)) * c.val ∧
      (H₀ * aeval γ₀.val t).map (algebraMap E K) =
        cT cK c.val * ((H₀.map (algebraMap E K)) * aeval (γ₀.val.map (algebraMap E K)) m) * c.val := by sorry
