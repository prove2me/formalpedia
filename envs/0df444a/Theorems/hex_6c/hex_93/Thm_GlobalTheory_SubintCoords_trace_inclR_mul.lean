-- Prove2me | Theorems.hex_6c.hex_93.Thm_GlobalTheory_SubintCoords_trace_inclR_mul
-- name    : GlobalTheory.SubintCoords.trace_inclR_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:10.880921+00:00
-- url     : https://prove2.me/theorems/6c93fff2-af29-52c4-8693-4562e388e8f1
-- title:
--   Subint Coords: trace incl R mul
-- statement:
--   The Subint Coords construction uses the trace incl R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceNondegenerateCoordinateChange.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceNondegenerateCoordinateChange.lean#L23-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegenerateCoordinateChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SubintCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SubintCoords.trace_inclR_mul [FiniteDimensional F E] (c : E) (y : AE F E) :
    Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) c * y) =
      ∑ i, algebraMap F (AF F) (Algebra.trace F E (c * Module.finBasis F E i)) *
        (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).repr y i := by sorry
