-- Prove2me | Theorems.hex_6e.hex_9f.Thm_GlobalTheory_SplitDecomp_real_idem_mul
-- name    : GlobalTheory.SplitDecomp.real_idem_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:19:13.04397+00:00
-- url     : https://prove2.me/theorems/6e9fff7e-31d1-53b5-8a66-960929f01ae3
-- title:
--   Split Decomp: real idem mul
-- statement:
--   The Split Decomp construction uses the real idem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitarySupportedSplitPlacesEqProdLocalParts.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitarySupportedSplitPlacesEqProdLocalParts.lean#L16-L26

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySupportedSplitPlacesEqProdLocalParts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitDecomp
open GlobalTheory.SplitCut GlobalTheory.FinPl
variable {D : D7}

theorem GlobalTheory.SplitDecomp.real_idem_mul (y : AE D) (hy : infPart D y = 0) :
    algebraMap (AF D.host.F) (AE D) (pairA D.host.F 1 0) * y = 0 := by sorry
