-- Prove2me | Theorems.hex_8c.hex_90.Thm_GlobalTheory_KerDia_Eqv_opOf_equiv
-- name    : GlobalTheory.KerDia.Eqv.opOf_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:19.771002+00:00
-- url     : https://prove2.me/theorems/8c902801-7b98-55cb-8b99-e922064faf73
-- title:
--   Eqv: op Of equiv
-- statement:
--   The Eqv construction uses the op Of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L280-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L280-L294

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 MvPolynomial
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {n : ℕ}

theorem GlobalTheory.KerDia.Eqv.opOf_equiv {a b : ℕ} (s' s : ι → ℤ) (cD : ι → ℂ) {G G' : VCx ι a b → ℂ} (hG : ContDiff ℂ ⊤ G) (γ : GL (Fin a) E)
    (γ' : GL (Fin b) E) (c c' : Kˣ) {ρ ρ' : ℂ} (hρ : ρ' ≠ 0)
    (h : ∀ z, ρ' * G' z = (detPow emb σ γ s')⁻¹ * detPow emb σ γ' s * σ ((c' * c⁻¹ : Kˣ) : K) * ρ *
      G (TE.mulL (matAt emb σ γ'⁻¹) (matAt emb σ γ) z))
    {x : Fr emb σ a → ℂ} {P : Pol ℂ ι a} (hP : fnOf (Gr emb σ a) 0 1 P = fun y => (∏ τ, deFr y τ ^ s' τ) * x y) (y' : Fr emb σ b) :
    ρ' * opOf emb σ s' s cD G' (trFr emb σ γ c x) y' = σ c' * (ρ * opOf emb σ s' s cD G x (GlobalTheory.Mem.Col2.frMul emb σ γ'⁻¹ y')) := by sorry
