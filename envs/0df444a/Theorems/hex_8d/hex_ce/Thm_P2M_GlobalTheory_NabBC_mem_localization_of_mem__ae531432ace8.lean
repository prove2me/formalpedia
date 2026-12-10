-- Prove2me | Theorems.hex_8d.hex_ce.Thm_P2M_GlobalTheory_NabBC_mem_localization_of_mem__ae531432ace8
-- name    : P2M_GlobalTheory_NabBC_mem_localization_of_mem__ae531432ace8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:44:44.240107+00:00
-- url     : https://prove2.me/theorems/8dce33ef-78bc-5120-b487-adc19de1457b
-- title:
--   P2 M Global Theory Nab BC mem localization of mem  ae531432ace8: P2 M Global Theory Nab BC mem localization of mem  ae531432ace8
-- statement:
--   The P2 M Global Theory Nab BC mem localization of mem  ae531432ace8 construction uses the P2 M Global Theory Nab BC mem localization of mem  ae531432ace8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeBaseChangeSpanProof.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeBaseChangeSpanProof.lean#L19-L21

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_e4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TensorLatSpan
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_31.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeBaseChangeSpanProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_50.hex_3b.Thm_P2M_Formalism_L2_SG_Pf_mem_localization_of_mem__f7e80dd4cc47
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.BasicNotions MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.NabBC
variable {K₀ K : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K]

theorem P2M_GlobalTheory_NabBC_mem_localization_of_mem__ae531432ace8 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (p : Ideal R) [p.IsPrime]
    {L : Submodule R W} {x : W} (h : x ∈ L) : x ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry

alias «GlobalTheory».«NabBC».«mem_localization_of_mem'» := P2M_GlobalTheory_NabBC_mem_localization_of_mem__ae531432ace8
