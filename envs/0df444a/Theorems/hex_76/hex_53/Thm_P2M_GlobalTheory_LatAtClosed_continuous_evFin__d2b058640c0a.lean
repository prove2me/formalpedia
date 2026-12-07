-- Prove2me | Theorems.hex_76.hex_53.Thm_P2M_GlobalTheory_LatAtClosed_continuous_evFin__d2b058640c0a
-- name    : P2M_GlobalTheory_LatAtClosed_continuous_evFin__d2b058640c0a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:23.187742+00:00
-- url     : https://prove2.me/theorems/7653b61e-2f84-58d3-aee4-3b09f16a53ff
-- title:
--   P2 M Global Theory Lat At Closed continuous ev Fin  d2b058640c0a: P2 M Global Theory Lat At Closed continuous ev Fin  d2b058640c0a
-- statement:
--   The P2 M Global Theory Lat At Closed continuous ev Fin  d2b058640c0a construction uses the P2 M Global Theory Lat At Closed continuous ev Fin  d2b058640c0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIsClosed.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIsClosed.lean#L34-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LatAtClosed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LatAtClosed_continuous_evFin__d2b058640c0a (v : Pl F) : Continuous (evFin F v) := by sorry

alias «GlobalTheory».«LatAtClosed».«continuous_evFin'» := P2M_GlobalTheory_LatAtClosed_continuous_evFin__d2b058640c0a
