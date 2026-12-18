-- Prove2me | Theorems.hex_77.hex_1c.Thm_P2M_GlobalTheory_PDiv_dUnit_mul__map_cf150fd6f211
-- name    : P2M_GlobalTheory_PDiv_dUnit_mul__map_cf150fd6f211
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:28:02.140592+00:00
-- url     : https://prove2.me/theorems/771cd5ef-cdd5-516c-92ce-91eb80b8e5c1
-- title:
--   P2 M Global Theory PDiv d Unit mul  map cf150fd6f211: P2 M Global Theory PDiv d Unit mul  map cf150fd6f211
-- statement:
--   The P2 M Global Theory PDiv d Unit mul  map cf150fd6f211 construction uses the P2 M Global Theory PDiv d Unit mul  map cf150fd6f211 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L71-L87

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4d.hex_b3.Thm_P2M_Formalism_L2_LamCM_IsLocGen_mul__c4e282433e61
import Theorems.hex_6f.hex_3d.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_HoloOn_mul__28453790b1f6
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
noncomputable section
open GlobalTheory GlobalTheory.PDiv
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

theorem P2M_GlobalTheory_PDiv_dUnit_mul__map_cf150fd6f211 (f g : A →ₐc[R] B) (t : A ⊗[R] A) :
    dUnit R (LinearMap.mul' R B (TensorProduct.map (f : A →ₗ[R] B) (g : A →ₗ[R] B) t)) =
      cotMap g (dUnit R (restrZeroLeft R A t)) +
        cotMap f (dUnit R (restrZeroLeft R A (TensorProduct.comm R A A t))) := by sorry

alias «GlobalTheory».«PDiv».«dUnit_mul'_map» := P2M_GlobalTheory_PDiv_dUnit_mul__map_cf150fd6f211
