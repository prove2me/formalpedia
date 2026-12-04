-- Prove2me | Theorems.hex_8c.hex_63.Thm_GlobalTheory_NL_PerS_core_gen
-- name    : GlobalTheory.NL.PerS.core_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:17:35.569724+00:00
-- url     : https://prove2.me/theorems/8c63333d-ff2f-5a5d-b149-36309a18cb2b
-- title:
--   Per S: core gen
-- statement:
--   The Per S construction uses the core gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L252-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L252-L378

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_26.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PerS
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {W : LocWach PD LL O v n} {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.PerS.core_gen (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n)
    (ζ : LL) (ι : LL →ₐ[Qp] BdR) (hιK : ∀ c : K₀, ι (W.emb i c) = algebraMap K₀ BdR c) (hζ : ι ζ = zS)
    (hι : ∀ c, ι c ∈ PD.Fil 0) (hA : ∀ w, ιdR w ∈ PD.Fil 0) (u : BdR) (hu0 : u ∈ PD.Fil 0)
    (hu : ιdR p1 * u = 1) (m : ℕ) (hinj : Function.Injective inclR)
    (c : RW) (hc : c = (inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ m)
    (hS1 : ∀ x ∈ W.N T, ∃ y : TW (O ⊗[Zl] Ai) T,
      TWincl inclR T y = TensorProduct.map (LinearMap.mulLeft O c) LinearMap.id (E.jD T x))
    (hS2 : ∀ t : ↥T.L.T, (c ⊗ₜ[O] t : TW RW T) ∈ Submodule.span O {z : TW RW T | ∃ a : O ⊗[Zl] Ai,
      ∃ y ∈ W.N T, z = TensorProduct.map (LinearMap.mulLeft O (inclR a)) LinearMap.id (E.jD T y)}) :
    ∃ Ψ : ↥(W.N T) → T.V ⊗[Qp] BdR, (∀ x, Ψ x ∈ FilV PD (LL := LL) (V := T.V) 0) ∧
      (∀ z ∈ FilV PD (LL := LL) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → BdR) (x : Fin m → ↥(W.N T)),
        (∀ j, b j ∈ PD.Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧
      ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → Ct.levB T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ,
        mulVR T (tS ^ a) (Ψ x) - ∑ r ∈ Finset.range M,
          mulVR T (tS ^ r) (ιV PD (LL := LL) (V := T.V) (Ct.levB T i ζ x ((r : ℤ) - (a : ℤ)))) ∈
        compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) ((M : ℤ) - c) := by sorry
