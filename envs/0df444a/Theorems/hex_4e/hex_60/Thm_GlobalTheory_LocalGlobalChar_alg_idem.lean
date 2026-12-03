-- Prove2me | Theorems.hex_4e.hex_60.Thm_GlobalTheory_LocalGlobalChar_alg_idem
-- name    : GlobalTheory.LocalGlobalChar.alg_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:47.752156+00:00
-- url     : https://prove2.me/theorems/4e60da77-78f1-5528-98bf-b47c17609a75
-- title:
--   Local Global Char: alg idem
-- statement:
--   The Local Global Char construction uses the alg idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L159-L161

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport
variable {D : D7}

theorem GlobalTheory.LocalGlobalChar.alg_idem {a : AF D.host.F} (h : a * a = a) :
    algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) a * algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) a =
      algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) a := by sorry
