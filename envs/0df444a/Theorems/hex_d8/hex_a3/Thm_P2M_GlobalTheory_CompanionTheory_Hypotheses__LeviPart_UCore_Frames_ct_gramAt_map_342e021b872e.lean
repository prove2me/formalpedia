-- Prove2me | Theorems.hex_d8.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_ct_gramAt_map_342e021b872e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_ct_gramAt_map_342e021b872e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:50:58.054487+00:00
-- url     : https://prove2.me/theorems/d8a34929-a7ce-5940-b10a-4c2396a7e824
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames ct gram At map 342e021b872e: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames ct gram At map 342e021b872e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames ct gram At map 342e021b872e construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames ct gram At map 342e021b872e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L378-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L378-L383

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_d6.hex_d5.Def_GroundTheory_PAdicHodge_Admissible
import Definitions.hex_6e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermRestrictSmoothModerate
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Frames
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_ct_gramAt_map_342e021b872e (V : HSp D) (τ : D.what₂.Tau) {p q : Type} (A : Matrix (Fin V.rank) p D.host.E)
    (B : Matrix (Fin V.rank) q D.host.E) [Fintype p] :
    (A.map (tauE D τ))ᴴ * gramAt D V τ * B.map (tauE D τ) =
      (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) A * V.gram * B).map (tauE D τ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Frames».«ct_gramAt_map» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_ct_gramAt_map_342e021b872e
