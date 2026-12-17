-- Prove2me | Theorems.hex_67.hex_de.Thm_GlobalTheory_Mum_Tens_nonempty_factor
-- name    : GlobalTheory.Mum.Tens.nonempty_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:30:47.56005+00:00
-- url     : https://prove2.me/theorems/67defebc-0f6c-59f7-a245-695e85e56bd4
-- title:
--   Tens: nonempty factor
-- statement:
--   The Tens construction uses the nonempty factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraicFactorOfUnimodularTensor.lean#L64-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraicFactorOfUnimodularTensor.lean#L64-L109

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_bf.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataMatrixActionRingHomPropertiesStatement
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionCompatibleWithDegenerationStatement
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionPropsStatement
import Definitions.hex_37.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataLatticeFactorPropsStatement
import Definitions.hex_7b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjMumfordTensorPowerOfPosDefStatement
import Definitions.hex_97.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegDataPeriodsBalancedMatrixActionStatement
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorPairingFactorInclusionPeriodsStatement
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensor
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.Tens.nonempty_factor : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) →
    ∀ (D D' : DegData R (maximalIdeal R)) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ),
      ((W + W.transpose).map (Int.cast : ℤ → ℝ)).PosDef → IsUnit (W + W.transpose).det →
      ∀ T : Tens D.toPre D'.toPre W, 1 ≤ r → (∃ F : Factor D.toPre D'.toPre, F.Alg) := by sorry
