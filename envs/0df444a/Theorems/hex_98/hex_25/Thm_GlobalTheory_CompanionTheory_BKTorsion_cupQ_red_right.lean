-- Prove2me | Theorems.hex_98.hex_25.Thm_GlobalTheory_CompanionTheory_BKTorsion_cupQ_red_right
-- name    : GlobalTheory.CompanionTheory.BKTorsion.cupQ_red_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:53.167708+00:00
-- url     : https://prove2.me/theorems/98254dd3-9e7a-57a0-864f-e1d4ca623c2c
-- title:
--   BKTorsion: cup Q red right
-- statement:
--   The BKTorsion construction uses the cup Q red right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoCokernelOfDualityEuler.lean#L156-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoCokernelOfDualityEuler.lean#L156-L167

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler
import Theorems.hex_e3.hex_b8.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDualLat1_flip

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
include ha

theorem GlobalTheory.CompanionTheory.BKTorsion.cupQ_red_right (c : G → ↥LA.T ⧸ aT LA a) (d' : ↥(latticeCocycles LA')) (x : G × G) :
    (Submodule.Quotient.mk (cupQ LA LA' P a c (redT LA' _ d') x) : LL ⧸ L1.T) =
      torsionPairing PD (isDualLat1_flip PD hd) L1 hL1 (io LA a (c x.1))
        (actT LA' x.1 (evT LA' x.2 d')) := by sorry
