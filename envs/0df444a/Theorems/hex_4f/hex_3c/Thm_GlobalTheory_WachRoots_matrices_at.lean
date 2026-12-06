-- Prove2me | Theorems.hex_4f.hex_3c.Thm_GlobalTheory_WachRoots_matrices_at
-- name    : GlobalTheory.WachRoots.matrices_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:16:46.402478+00:00
-- url     : https://prove2.me/theorems/4f3c651d-de68-5f75-b9ed-f27b5857cae8
-- title:
--   Wach Roots: matrices at
-- statement:
--   The Wach Roots construction uses the matrices at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L224-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L224-L256

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) (T : LocLat G Qp LL O) (i : ZMod f) (ζ : LL)

theorem GlobalTheory.WachRoots.matrices_at [CharZero LL] {n : ℕ} (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (U : Fin n → ℤ)
    (hU : ∀ a, 0 ≤ U a) (d : Fin n → T.V ⊗[Qp] BdR) (hd : LinearIndependent LL d)
    (hζ : IsPrimitiveRoot ζ (PD.p ^ W.s)) (hS : SpanIsLines (W.levN T i ζ) U d LL)
    (hS' : phiNlev W T i ζ = shiftSer 0 (Submodule.span LL (Set.range d))) (γ : W.Gam) (P Γ : Mx (LetA O f) n n)
    (hP : ∀ k, W.φD T (b k : W.DD T) = ∑ m, P m k • (b m : W.DD T))
    (hΓ : ∀ k, W.γD T γ (b k : W.DD T) = ∑ m, Γ m k • (b m : W.DD T)) (χ : LL) (hχ : χ ≠ 0)
    (hγ : ∀ (x : ↥(W.N T)) (j : ℤ), W.levN T i ζ ⟨_, W.N_Γ T γ x x.2⟩ j = χ ^ j • W.levN T i ζ x j) :
    ∃ G H : (Mx LL⟦X⟧ n n)ˣ,
      P.map (W.lev i ζ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) * (H : Mx LL⟦X⟧ n n) ∧
      Γ.map (W.lev i ζ) *
          ((G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) := by sorry
