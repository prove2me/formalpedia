-- Prove2me | Theorems.hex_ad.hex_7c.Thm_P2M_GlobalTheory_ThetaRatPair_det_ne_of_sig__7c5a511ef169
-- name    : P2M_GlobalTheory_ThetaRatPair_det_ne_of_sig__7c5a511ef169
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:10.091808+00:00
-- url     : https://prove2.me/theorems/ad7cf5f5-e1bc-5c25-9d88-5e2ec4adfae3
-- title:
--   P2 M Global Theory Theta Rat Pair det ne of sig  7c5a511ef169: P2 M Global Theory Theta Rat Pair det ne of sig  7c5a511ef169
-- statement:
--   The P2 M Global Theory Theta Rat Pair det ne of sig  7c5a511ef169 construction uses the P2 M Global Theory Theta Rat Pair det ne of sig  7c5a511ef169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeOfSig.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeOfSig.lean#L35-L42

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_1d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeOfSig
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatPair

theorem P2M_GlobalTheory_ThetaRatPair_det_ne_of_sig__7c5a511ef169 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n r s : ℕ}
    (B : Base F E) (J : Matrix (Fin n) (Fin n) E) (h : ∀ w, HasSig (Complex.I • J.map (B.emb w).1) r s) : J.det ≠ 0 := by sorry

alias «GlobalTheory».«ThetaRatPair».«det_ne_of_sig'» := P2M_GlobalTheory_ThetaRatPair_det_ne_of_sig__7c5a511ef169
