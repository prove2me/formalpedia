-- Prove2me | Theorems.hex_c7.hex_be.Thm_GlobalTheory_DelParam_ring_of_const
-- name    : GlobalTheory.DelParam.ring_of_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:41.777822+00:00
-- url     : https://prove2.me/theorems/c7be4040-d452-5f12-8ed4-9de230c0d64d
-- title:
--   Del Param: ring of const
-- statement:
--   The Del Param construction uses the ring of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L26-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L26-L79

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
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
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ} [Fact l.Prime]
omit [Fact l.Prime]

theorem GlobalTheory.DelParam.ring_of_const {e : ℕ} (ξ : O⟦X⟧) (hξ : Associated ξ (X ^ W.DelF.card))
    (hs : W.DelF.card ≠ 0) (hinv : ∀ δ ∈ W.DelF, W.γ₀ δ ξ = ξ)
    (hfree : ∀ b : O⟦X⟧, ∃! G : Fin W.DelF.card → O⟦X⟧,
      b = ∑ k : Fin W.DelF.card, X ^ (k : ℕ) * (G k).subst ξ)
    (hrange : ∀ b : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ b = b) ↔ ∃ g : O⟦X⟧, b = g.subst ξ)
    (E : Polynomial O) (hA : EisAt W l e ξ E) (ϖ : Fin e → O)
    (hE : E = ∏ τ, (Polynomial.X - Polynomial.C (ϖ τ)))
    (hv : ∀ τ, v (algebraMap O LL (ϖ τ)) = ((1 / (e : ℚ) : ℚ) : WithTop ℚ))
    (E₁ : Polynomial Qp) (h1 : E.map (algebraMap O LL) = E₁.map (algebraMap Qp LL))
    (x : K) (hx : Polynomial.aeval x E₁ = 0) :
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e W.DelF.card (fun _ => ξ) (fun _ => E) := by sorry
