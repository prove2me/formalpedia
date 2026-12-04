-- Prove2me | Theorems.hex_53.hex_79.Thm_GlobalTheory_RegularRing_indepB
-- name    : GlobalTheory.RegularRing.indepB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:22.780814+00:00
-- url     : https://prove2.me/theorems/53793e51-bd49-5726-9988-ff99e68f3acc
-- title:
--   Regular Ring: indep B
-- statement:
--   The Regular Ring construction uses the indep B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismOfRegular.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismOfRegular.lean#L108-L115

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RegularRing
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
variable [IsDomain B]

theorem GlobalTheory.RegularRing.indepB (hf : FracInv PD) (ρ : Representation LL G V) {ι : Type} (d : ι → ↥(DcrisK₀ PD ρ))
    (hd : LinearIndependent K₀ d) : LinearIndependent B fun i => (d i : B ⊗[Qp] V) := by sorry
