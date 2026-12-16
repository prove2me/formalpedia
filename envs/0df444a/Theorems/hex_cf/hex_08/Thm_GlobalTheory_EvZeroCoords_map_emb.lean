-- Prove2me | Theorems.hex_cf.hex_08.Thm_GlobalTheory_EvZeroCoords_map_emb
-- name    : GlobalTheory.EvZeroCoords.map_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:12.154918+00:00
-- url     : https://prove2.me/theorems/cf082f2a-2a8f-5e7f-b915-b0ceb728a1aa
-- title:
--   Ev Zero Coords: map emb
-- statement:
--   The Ev Zero Coords construction uses the map emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleThetaLift.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleThetaLift.lean#L107-L113

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGlobalSum
import Definitions.hex_4a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLatticePointOfIntegralSplitPlaceCoor
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLift
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EvZeroCoords.map_emb {v : Pl F} (τ : E →ₐ[F] Fv F v) {p m m₁ : ℕ} (z : Matrix (Fin p) (Fin m₁) (AE F E))
    (ι : Matrix (Fin m) (Fin m₁) E) :
    (incM F (1 : Matrix (Fin p) (Fin p) E) * z * (incM F ι)ᵀ).map (piW τ) = z.map (piW τ) * (ι.map τ)ᵀ := by sorry
