-- Prove2me | Theorems.hex_7e.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_card_le_card_a0eb4ab3b3cb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_card_le_card_a0eb4ab3b3cb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:34:38.791789+00:00
-- url     : https://prove2.me/theorems/7e090fb7-8e85-561e-aa00-df61a2ce4717
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames card le card a0eb4ab3b3cb: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames card le card a0eb4ab3b3cb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames card le card a0eb4ab3b3cb construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames card le card a0eb4ab3b3cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L185-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L185-L209

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_d6.hex_d5.Def_GroundTheory_PAdicHodge_Admissible
import Definitions.hex_6e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermRestrictSmoothModerate
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open Formalism.REAL
variable {n n' : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_card_le_card_a0eb4ab3b3cb {κ : Type} [Fintype κ] [DecidableEq κ] {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (k : KG ε) (S : Set (Fin n)) [Fintype S] (C : Matrix (Fin n) κ ℂ)
    (hspan : Submodule.span ℂ (Set.range fun c => P *ᵥ C.col c) =
      (Submodule.span ℂ (Set.range fun j : S => (Pi.single (j : Fin n) (1 : ℂ) : Fin n → ℂ))).map
        (toMK k).mulVecLin)
    (L : Matrix κ (Fin n) ℂ) (hL : L * C = 1) : Fintype.card κ ≤ Fintype.card S := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Frames».«card_le_card» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_card_le_card_a0eb4ab3b3cb
