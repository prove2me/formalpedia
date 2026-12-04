-- Prove2me | Theorems.hex_c9.hex_dd.Thm_GlobalTheory_CompanionTheory_BKTorsion_cupQ_flip
-- name    : GlobalTheory.CompanionTheory.BKTorsion.cupQ_flip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:46.193659+00:00
-- url     : https://prove2.me/theorems/c9dd86f5-812d-53f2-add7-c6071622c1cf
-- title:
--   BKTorsion: cup Q flip
-- statement:
--   The BKTorsion construction uses the cup Q flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoCokernelOfDualityEuler.lean#L207-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoCokernelOfDualityEuler.lean#L207-L235

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include hd hL1 ha

theorem GlobalTheory.CompanionTheory.BKTorsion.cupQ_flip (hopen : IsOpen (Set.range (algebraMap O LL))) (hI : StableSub LA (aT LA a))
    {c : G → ↥LA.T ⧸ aT LA a} (hc : c ∈ quotientCocycles LA _ hI) (d' : ↥(latticeCocycles LA')) :
    CobO PD L1 (cupQ LA' LA P.flip a (redT LA' _ d') c) ↔
      CobO PD L1 (cupQ LA LA' P a c (redT LA' _ d')) := by sorry
