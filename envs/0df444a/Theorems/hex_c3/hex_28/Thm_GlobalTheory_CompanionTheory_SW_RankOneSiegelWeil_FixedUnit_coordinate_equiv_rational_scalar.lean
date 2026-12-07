-- Prove2me | Theorems.hex_c3.hex_28.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_FixedUnit_coordinate_equiv_rational_scalar
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit.coordinate_equiv_rational_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:52.691255+00:00
-- url     : https://prove2.me/theorems/c3288f2b-29c5-5772-9b64-77f5471ef01d
-- title:
--   Fixed Unit: coordinate equiv rational scalar
-- statement:
--   The Fixed Unit construction uses the coordinate equiv rational scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayLimit.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayLimit.lean#L97-L104

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_77.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnitStatement
import Definitions.hex_22.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyRealStatement
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnitsStatement
import Definitions.hex_d9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticePreservedCofinitelyByUnitStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeMeasureEqOneStatement
import Definitions.hex_2b.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit.coordinate_equiv_rational_scalar {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {d : ℕ} {b : Module.Basis (Fin d) F E}
    (hK : IsHomeomorph (cK (F := F) (E := E) R b)) (c : R) (X : Fin 1 → Fin 1 → E) :
    (eW R hK 1 1).symm (fun p => c * algebraMap F R (b.repr (X p.1 p.2.1) p.2.2)) =
      fun a i => (c ⊗ₜ[F] (1 : E)) * ratTup R X a i := by sorry
