-- Prove2me | Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
-- name    : P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:42.206086+00:00
-- url     : https://prove2.me/theorems/6888f790-b13b-497d-99b7-b29bdc613d33
-- title:
--   P2 M Global Theory Aut Fun Compare c T c T  3607afe2c5c7: P2 M Global Theory Aut Fun Compare c T c T  3607afe2c5c7
-- statement:
--   The P2 M Global Theory Aut Fun Compare c T c T  3607afe2c5c7 construction uses the P2 M Global Theory Aut Fun Compare c T c T  3607afe2c5c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L144-L145

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
variable (R : Type) [CommRing R] [Algebra F R]

theorem P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7 {m p : Type} (A : Matrix m p E) : cT (hc.sig : E →+* E) (cT (hc.sig : E →+* E) A) = A := by sorry

alias «GlobalTheory».«AutFunCompare».«cT_cT'» := P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
