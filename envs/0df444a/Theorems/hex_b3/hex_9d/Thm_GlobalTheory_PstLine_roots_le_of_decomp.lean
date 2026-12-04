-- Prove2me | Theorems.hex_b3.hex_9d.Thm_GlobalTheory_PstLine_roots_le_of_decomp
-- name    : GlobalTheory.PstLine.roots_le_of_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:33:05.045151+00:00
-- url     : https://prove2.me/theorems/b39d409c-08e2-54db-8f77-00635bb942e4
-- title:
--   Pst Line: roots le of decomp
-- statement:
--   The Pst Line construction uses the roots le of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L438-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L438-L465

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
  [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
  {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {a : ℕ}

theorem GlobalTheory.PstLine.roots_le_of_decomp {L₁ L₂ L : FinExt l} (hL₁ : L₁.1 ≤ L.1) (hL₂ : L₂.1 ≤ L.1)
    (r₂ : ↥(Dec (F := E) A) →* GL (Fin a) ↥L₂.1) (c₁ : ↥(Dec (F := E) A) →* GL (Fin 1) ↥L₁.1)
    (hp₁ : IsPst P (Bw.repE L₁ c₁))
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P (Bw.repE L₁ c₁))]
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P (Bw.repE L₂ r₂))]
    (u : Fin a → ↥L.1) (hu0 : u ≠ 0)
    (hu : ∀ g, ((upRep hL₂ a r₂) g : Matrix (Fin a) (Fin a) ↥L.1).mulVec u =
      IntermediateField.inclusion hL₁ ((c₁ g : Matrix (Fin 1) (Fin 1) ↥L₁.1) 0 0) • u) (σ : ↥(Weil h))
    {n : ℕ} {e : Fin n → ↥L.1} {B : Fin n → (Fin a → ↥L.1) →ₗ[ℚ_[l]] (Fin a → ↥L₂.1)}
    (hB : ∀ i g y, B i (Bw.repE L (upRep hL₂ a r₂) g y) = Bw.repE L₂ r₂ g (B i y))
    (hs : ∀ y, ∑ i, e i • incV hL₂ a (B i y) = y) :
    (wdRho P ι Bw h hj (Bw.repE L₁ c₁) σ).charpoly.roots ≤
      (wdRho P ι Bw h hj (Bw.repE L₂ r₂) σ).charpoly.roots := by sorry
