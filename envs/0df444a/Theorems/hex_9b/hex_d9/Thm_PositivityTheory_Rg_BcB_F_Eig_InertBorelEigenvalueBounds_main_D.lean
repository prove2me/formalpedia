-- Prove2me | Theorems.hex_9b.hex_d9.Thm_PositivityTheory_Rg_BcB_F_Eig_InertBorelEigenvalueBounds_main_D
-- name    : PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.main_D
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:32.650557+00:00
-- url     : https://prove2.me/theorems/9bd9734a-50d7-512a-98a0-9c2a421dfb5b
-- title:
--   Inert Borel Eigenvalue Bounds: main D
-- statement:
--   The Inert Borel Eigenvalue Bounds construction uses the main D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L224-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L224-L261

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_a2.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_ExtremeU
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_79.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantHeckeOperatorsCommuteStatement
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AbsEigB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG PositivityTheory.SphericalProduct
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.main_D [CompleteSpace L] {ϖ : L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (D : CassData (GU σ n))
    (hDJ : D.J = IwU σ n) (hDN : ∀ g : GU σ n, g ∈ D.N ↔ IsUniM (g : GL (Fin n) L))
    (hDNm : ∀ g : GU σ n, g ∈ D.Nm ↔ IsLowUniM (g : GL (Fin n) L))
    (hDT : ∀ g : GU σ n, g ∈ D.T ↔ IsDiagM (g : GL (Fin n) L))
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GU σ n) V) (hA : IsAdmissible ρ)
    (hsph : fixed ρ (KU σ n) ≠ ⊥) (β : Fin (n / 2) → ℂˣ) (f : V →ₗ[ℂ] GlobalTheory.LFun.psSpaceU σ q β)
    (hf : Function.Injective f) (hfe : ∀ (g : GU σ n) (v : V), f (ρ g v) = GlobalTheory.LFun.psFunU σ q β g (f v)) :
    ∃ y : fixed ρ D.J, y ≠ 0 ∧ ∀ t : GU σ n, IsDiagM (t : GL (Fin n) L) → IsStrictDom (t : GL (Fin n) L) →
      ∀ U : Module.End ℂ (fixed ρ D.J), PositivityTheory.Lbc.IsHeckeOpG ρ D.J t U →
        U y = chiDeltaU q (fun i => (β i : ℂ)) t • y := by sorry
