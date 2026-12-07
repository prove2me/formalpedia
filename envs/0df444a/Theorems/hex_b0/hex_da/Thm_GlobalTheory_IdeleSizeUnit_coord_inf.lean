-- Prove2me | Theorems.hex_b0.hex_da.Thm_GlobalTheory_IdeleSizeUnit_coord_inf
-- name    : GlobalTheory.IdeleSizeUnit.coord_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:14.744532+00:00
-- url     : https://prove2.me/theorems/b0daa1e0-b410-5b4b-b398-ecb716052daf
-- title:
--   Idele Size Unit: coord inf
-- statement:
--   The Idele Size Unit construction uses the coord inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecaySizeArchimedeanUnitInvariant.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecaySizeArchimedeanUnitInvariant.lean#L13-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_2f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariant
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
open GlobalTheory GlobalTheory.IdeleSizeUnit

theorem GlobalTheory.IdeleSizeUnit.coord_inf (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : InfinitePlace F) (x : AE F E) (i : Fin (Module.finrank F E)) :
    haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
    GlobalTheory.AdelicU.evInf F w (GlobalTheory.IdeleDecay.coord F E x i) =
      (Algebra.TensorProduct.basis w.Completion (Module.finBasis F E)).repr (GlobalTheory.AdelicU.compInf F E w x) i := by sorry
