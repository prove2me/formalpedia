-- Prove2me | Theorems.hex_82.hex_4c.Thm_UpperTheory_Gal_Ord_ordGen
-- name    : UpperTheory.Gal.Ord.ordGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:08:20.306351+00:00
-- url     : https://prove2.me/theorems/824ce0d4-3f1a-5727-84a5-dcd906b507e3
-- title:
--   Ord: ord Gen
-- statement:
--   The Ord construction uses the ord Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/OrdGen.lean#L68-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/OrdGen.lean#L68-L174

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_68.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_NotMem
import Definitions.hex_d4.hex_be.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Point
import Definitions.hex_98.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_CohHomNatCastZero
import Definitions.hex_56.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_NotLeSpanImage
import Definitions.hex_67.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_KsCore
import Definitions.hex_bd.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PullFrobIter
import Definitions.hex_6d.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_DualZeroOfSpan
import Definitions.hex_72.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_RadicalStalk
import Definitions.hex_c5.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OrdPull
import Definitions.hex_c2.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Factor
import Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullbackStatement
import Definitions.hex_d3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompDiagonalBundleStatement
import Definitions.hex_11.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsDeRhamPairingStatement
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFilStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRealiseKodairaSpencerDirectionStatement
import Definitions.hex_39.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OrdGen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_d4.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_ActionLaws_comap
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct

theorem UpperTheory.Gal.Ord.ordGen :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → (p : R) ∈ IsLocalRing.maximalIdeal R → D.m = 1 → ∀ (i : Fin D.a) (w : Ideal (𝓞 D.F)), (IsLocalRing.maximalIdeal R).comap (b.t i) = w → ∀ (M : Model b N) (z : M.X), M.s.base z = IsLocalRing.closedPoint R → (∀ z' : M.X, M.s.base z' = IsLocalRing.closedPoint R → z' ⤳ z → z' = z) → ∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ M.X), (∀ q, y.base q = z) → IsWOrd M.univ w y := by sorry
