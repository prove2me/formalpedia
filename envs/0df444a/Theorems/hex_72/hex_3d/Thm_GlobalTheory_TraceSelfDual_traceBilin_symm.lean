-- Prove2me | Theorems.hex_72.hex_3d.Thm_GlobalTheory_TraceSelfDual_traceBilin_symm
-- name    : GlobalTheory.TraceSelfDual.traceBilin_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:12:46.945463+00:00
-- url     : https://prove2.me/theorems/723d3c86-f268-5893-9da3-79c739ef4eb2
-- title:
--   Trace Self Dual: trace Bilin symm
-- statement:
--   The Trace Self Dual construction uses the trace Bilin symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSelfDualTrace.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSelfDualTrace.lean#L25-L26

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_72.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.TraceSelfDual
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [Field R] [Algebra F R]
  (ι : Type) [Fintype ι]

theorem GlobalTheory.TraceSelfDual.traceBilin_symm (x y : ι → R ⊗[F] E) : traceBilin R ι x y = traceBilin R ι y x := by sorry
