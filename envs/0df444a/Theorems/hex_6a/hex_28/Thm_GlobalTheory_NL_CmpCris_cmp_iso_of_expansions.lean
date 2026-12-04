-- Prove2me | Theorems.hex_6a.hex_28.Thm_GlobalTheory_NL_CmpCris_cmp_iso_of_expansions
-- name    : GlobalTheory.NL.CmpCris.cmp_iso_of_expansions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:48:28.978886+00:00
-- url     : https://prove2.me/theorems/6a283dc0-1bce-5f93-8756-73a42a69c7ee
-- title:
--   Cmp Cris: cmp iso of expansions
-- statement:
--   The Cmp Cris construction uses the cmp iso of expansions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CmpIsoOfExpansions.lean#L139-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CmpIsoOfExpansions.lean#L139-L200

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_4e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZeroStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem GlobalTheory.NL.CmpCris.cmp_iso_of_expansions [NeZero n] (hinj : Function.Injective (algebraMap O LL))
    (T : LocLat G Qp LL O) (ex : ZMod n → ↥(W.N T) → ℤ → T.V ⊗[Qp] B)
    (hcmp : ∀ i x, W.cmp T ((letE i : LetA O n) • x) = ex i x 0)
    (hstd : ∀ i, Std (DcrisL PD T.ρ (W.emb i)) (latSpan (LL := LL) (ex i)))
    (hsup : (⨆ i, DcrisL PD T.ρ (W.emb i)) = Dcris PD T.ρ)
    (hind : iSupIndep fun i => DcrisL PD T.ρ (W.emb i))
    {r : ℕ} (nb : Module.Basis (Fin r) (LetA O n) ↥(W.N T))
    (hvan : ∀ i (y : ↥(W.N T)), (∃ f ∈ latSpan (LL := LL) (ex i), ∀ j : ℤ,
      ex i y j = f (j - ((1 : ℕ) : ℤ))) → ∀ j, nb.repr y j ∈ van W i 1 1)
    (hφ : ∀ (i : ZMod n) (x : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T),
      ex i ⟨W.Q ^ m • W.φD T (x : W.DD T), hx⟩ 0 =
        ∑ᶠ j : ℕ, PowerSeries.coeff j (W.lev i 1 (W.Q ^ m)) •
          (((PD.p : LL) ^ ((0 : ℤ) - (j : ℤ))) •
            φVB PD (LL := LL) (V := T.V) (ex (i - 1) x (0 - (j : ℤ))))) :
    GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison.CmpIso W PD.p T := by sorry
