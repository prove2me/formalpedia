-- Prove2me | Theorems.hex_8e.hex_2f.Thm_GlobalTheory_Cyc_GradedTorsion_of_basis
-- name    : GlobalTheory.Cyc.GradedTorsion.of_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:06.486669+00:00
-- url     : https://prove2.me/theorems/8e2f6d42-97cf-5bc8-91a6-ebfeba00f69c
-- title:
--   Graded Torsion: of basis
-- statement:
--   The Graded Torsion construction uses the of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoordEquivariant.lean#L233-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoordEquivariant.lean#L233-L264

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeTateBasisOfCrystallineOverKsStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevelStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOCStatement
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter TensorProduct Matrix
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.GradedTorsion
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.GradedTorsion.of_basis (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l)
    {T : Type} [AddCommGroup T] [Module ℤ_[l] T] (m : ℕ) (hlev : Lev l m)
    (ρ : ↥(Gj K m) →* (T →ₗ[ℤ_[l]] T)) (i : ℤ)
    (J : Set ℤ) (hfin : J.Finite) {d : ℕ} {M U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)}
    (b : Module.Basis (Fin d) ℤ_[l] T)
    (hb : ∀ (σ : ↥(Gj K m)) a j, M σ a j = zC (b.repr (ρ σ (b j)) a))
    {Dm : Matrix (Fin d) (Fin d) (PadicComplex l)} {g : GQ l}
    (hD : IsDec AI.actC P.χQ K m M Dm U g) (hHT : HTBasis AI.actC P.χQ (Gj K m) M J) :
    @TorsKilledBy ℤ_[l] _ _ _ _ _ _ _ ((Ideal.span {(l : ℤ_[l])}).adicModuleTopology _)
      (repQ AI (Gj K m) ρ i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ (2 + max 1 (rI l m J i))) := by sorry
