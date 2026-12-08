-- Prove2me | Theorems.hex_a2.hex_ff.Thm_P2M_GlobalTheory_KJInf_ClsVal_cSpan_eq_VV__4679fccf8065
-- name    : P2M_GlobalTheory_KJInf_ClsVal_cSpan_eq_VV__4679fccf8065
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:59:18.685504+00:00
-- url     : https://prove2.me/theorems/a2ffd0d6-da47-57c5-8dd8-4bcc99898656
-- title:
--   P2 M Global Theory KJInf Cls Val c Span eq VV  4679fccf8065: P2 M Global Theory KJInf Cls Val c Span eq VV  4679fccf8065
-- statement:
--   The P2 M Global Theory KJInf Cls Val c Span eq VV  4679fccf8065 construction uses the P2 M Global Theory KJInf Cls Val c Span eq VV  4679fccf8065 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvalAtJetMap.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvalAtJetMap.lean#L48-L53

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_22.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KJInf Formalism.L2.Forms Formalism.BasicNotions MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.ClsVal
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem P2M_GlobalTheory_KJInf_ClsVal_cSpan_eq_VV__4679fccf8065 {m : ℕ} (lam : ι → DomWeight m) : CSpan lam = Formalism.L2.DIV.VV ℂ lam := by sorry

alias «GlobalTheory».«KJInf».«ClsVal».«cSpan_eq_VV'» := P2M_GlobalTheory_KJInf_ClsVal_cSpan_eq_VV__4679fccf8065
