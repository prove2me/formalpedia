-- Prove2me | Theorems.hex_59.hex_bf.Thm_GlobalTheory_GoodLatCompare_mjLattice_congr
-- name    : GlobalTheory.GoodLatCompare.mjLattice_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:07.610555+00:00
-- url     : https://prove2.me/theorems/59bff8e4-0391-5af2-9fb9-33c2cf987559
-- title:
--   Good Lat Compare: mj Lattice congr
-- statement:
--   The Good Lat Compare construction uses the mj Lattice congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L36-L61

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G']

theorem GlobalTheory.GoodLatCompare.mjLattice_congr (A : FormsL LL Ks WL W G) (A' : FormsL LL Ks WL W G') (e : G' ≃* G)
    (hM : A'.MK = A.MK) (hρ : ∀ g, A'.ρ g = A.ρ (e g)) (hχ : ∀ g, A'.chi g = A.chi (e g))
    (J0 : Subgroup G) (lam0 : J0 →* LLˣ) (J0' : Subgroup G') (lam0' : J0' →* LLˣ)
    (hJ : ∀ g, g ∈ J0' ↔ e g ∈ J0) (hl : ∀ g (h' : g ∈ J0') (h : e g ∈ J0), lam0' ⟨g, h'⟩ = lam0 ⟨e g, h⟩)
    (eC : G → LL) (eC' : G' → LL) (he : ∀ g, eC' g = eC (e g)) :
    MjLattice A' J0' lam0' eC' ↔ MjLattice A J0 lam0 eC := by sorry
