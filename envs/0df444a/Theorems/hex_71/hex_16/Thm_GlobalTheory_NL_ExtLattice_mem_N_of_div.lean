-- Prove2me | Theorems.hex_71.hex_16.Thm_GlobalTheory_NL_ExtLattice_mem_N_of_div
-- name    : GlobalTheory.NL.ExtLattice.mem_N_of_div
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:36:21.092093+00:00
-- url     : https://prove2.me/theorems/7116906f-7d97-5c70-9e6e-be571fe669ea
-- title:
--   Ext Lattice: mem N of div
-- statement:
--   The Ext Lattice construction uses the mem N of div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachModuleOfXPowSmulFrobeniusGamma.lean#L47-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachModuleOfXPowSmulFrobeniusGamma.lean#L47-L219

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem GlobalTheory.NL.ExtLattice.mem_N_of_div {r : ℕ} (b : Fin r → W.DD T) (hbN : ∀ j, b j ∈ W.N T)
    (hspan : ∀ x ∈ W.N T, ∃ u : Fin r → LetA O n, x = ∑ i, u i • b i)
    (hli : ∀ u u' : Fin r → LetA O n, ∑ i, u i • b i = ∑ i, u' i • b i → u = u')
    (a : ℕ)
    (hdiv : ∀ (mm mm' : ℕ) (B G G₁ Pm P₁ P₁' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (LetA O n)),
      (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (W.X ^ a) • (G * B.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (B * G₁) →
      P₁ * P₁' = (W.Q ^ mm') • (1 : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (LetA O n)) →
      Pm * B.map W.φA = (W.Q ^ mm) • (B * P₁) → ∀ i j, W.X ^ a ∣ B i j)
    (M : ℕ) (m : W.DD T) (hφ : W.Q ^ M • (W.φD T m - m) ∈ W.N T)
    (hγ : ∃ y ∈ W.N T, W.γD T W.gam m - m = (letπ : LetA O n) • y)
    (hX : W.X ^ a • m ∈ W.N T) : m ∈ W.N T := by sorry
