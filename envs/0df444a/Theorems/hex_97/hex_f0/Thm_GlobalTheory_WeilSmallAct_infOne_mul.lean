-- Prove2me | Theorems.hex_97.hex_f0.Thm_GlobalTheory_WeilSmallAct_infOne_mul
-- name    : GlobalTheory.WeilSmallAct.infOne_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:56:40.604951+00:00
-- url     : https://prove2.me/theorems/97f0edb6-db8b-5dee-8524-05005f5125c5
-- title:
--   Weil Small Act: inf One mul
-- statement:
--   The Weil Small Act construction uses the inf One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L21-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilSmallAct.infOne_mul (a : AF F) : infOne F * a = inlA F (fstA F a) := by sorry
