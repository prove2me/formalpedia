-- Prove2me | Theorems.hex_51.hex_12.Thm_GlobalTheory_SplitSign_smul_eq_self_of_at
-- name    : GlobalTheory.SplitSign.smul_eq_self_of_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:09.698716+00:00
-- url     : https://prove2.me/theorems/5112f291-f01d-5fd2-9bff-572feb69ae59
-- title:
--   Split Sign: smul eq self of at
-- statement:
--   The Split Sign construction uses the smul eq self of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAntiInvariantSignAdeleSplitPlace.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAntiInvariantSignAdeleSplitPlace.lean#L60-L64

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagonalFixingDoublingMatrix
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAntiInvariantSignAdeleSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitSign
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitSign.smul_eq_self_of_at {M : Type} [AddCommGroup M] [Module (AF F) M] {v : Pl F} {z : M}
    (hz : At (evFin F v) z) : GlobalTheory.LatVac.liftV v 1 • z = z := by sorry
