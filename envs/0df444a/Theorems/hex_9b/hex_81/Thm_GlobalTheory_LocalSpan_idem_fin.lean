-- Prove2me | Theorems.hex_9b.hex_81.Thm_GlobalTheory_LocalSpan_idem_fin
-- name    : GlobalTheory.LocalSpan.idem_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:21:25.927048+00:00
-- url     : https://prove2.me/theorems/9b81cbe3-25ff-589b-90f8-2a3bd8906ff3
-- title:
--   Local Span: idem fin
-- statement:
--   The Local Span construction uses the idem fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorMemSpanLocalHeisenbergTranslates.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorMemSpanLocalHeisenbergTranslates.lean#L34-L60

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLattice
import Definitions.hex_62.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePoint
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_cb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanHeisenbergTranslatesOfVacuum
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_67.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorMemSpanLocalHeisenbergTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalSpan
variable {D : D7}

theorem GlobalTheory.LocalSpan.idem_fin (D : D7) (v : FinPl D) : idem D (.inl v) * idem D (.inl v) = idem D (.inl v) ∧
    cA D (idem D (.inl v)) = idem D (.inl v) ∧ infPart D (idem D (.inl v)) = 0 := by sorry
