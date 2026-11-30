-- Prove2me | Theorems.hex_a5.hex_37.Thm_Formalism_KernelCokernelLengths_length_theorems_with_earlier
-- name    : Formalism.KernelCokernelLengths.length_theorems_with_earlier
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:23.502169+00:00
-- url     : https://prove2.me/theorems/a537bc35-a8fe-5706-b017-f87dec9140ec
-- title:
--   Kernel Cokernel Lengths: length theorems with earlier
-- statement:
--   The Kernel Cokernel Lengths construction uses the length theorems with earlier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/LengthTheoremsWithEarlier.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/LengthTheoremsWithEarlier.lean#L34-L42

import Definitions.hex_c2.hex_94.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_DetLen
import Definitions.hex_e7.hex_1d.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RelZero
import Definitions.hex_c3.hex_88.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ColumnDegreeBound
import Definitions.hex_1b.hex_7a.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDegreeBound
import Definitions.hex_ac.hex_dd.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ExpRowD
import Definitions.hex_5b.hex_fe.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_InvConst
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
import Definitions.hex_7d.hex_a5.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_JumpShift
import Definitions.hex_62.hex_cd.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_PowBinom
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
import Definitions.hex_22.hex_0b.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_IdealPowerSumMem
import Definitions.hex_ca.hex_42.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ColThmC
import Definitions.hex_f7.hex_9a.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_FiltrationExponentHolds
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB
import Definitions.hex_c0.hex_63.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCokerEq
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA
import Definitions.hex_b1.hex_15.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_PdFacts
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
import Definitions.hex_d7.hex_34.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDJoint
import Definitions.hex_cf.hex_a2.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LemmaDJoint
import Definitions.hex_c6.hex_29.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_CokerTors
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Definitions.hex_5c.hex_64.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_RationalTailBoundCubic
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths

theorem Formalism.KernelCokernelLengths.length_theorems_with_earlier :
    (Formalism.KernelCokernelLengths.DetLen ∧ Formalism.KernelCokernelLengths.RelZero ∧ Formalism.KernelCokernelLengths.CDge ∧ Formalism.KernelCokernelLengths.RowD ∧ Formalism.KernelCokernelLengths.ExpRowD ∧ Formalism.KernelCokernelLengths.InvConst ∧ Formalism.KernelCokernelLengths.KerCoker ∧ Formalism.KernelCokernelLengths.JumpShift ∧ Formalism.KernelCokernelLengths.PowBinom ∧ Formalism.KernelCokernelLengths.HCoefLim ∧ Formalism.KernelCokernelLengths.QPow ∧ Formalism.KernelCokernelLengths.ColThmC ∧ Formalism.KernelCokernelLengths.FExp ∧ Formalism.KernelCokernelLengths.ThickB ∧ Formalism.KernelCokernelLengths.KerCokerEq ∧ Formalism.KernelCokernelLengths.CokerSurj ∧ Formalism.KernelCokernelLengths.ThickA ∧ Formalism.KernelCokernelLengths.PdFacts ∧ Formalism.KernelCokernelLengths.LenSplit ∧ Formalism.KernelCokernelLengths.TorsKerSum ∧ Formalism.KernelCokernelLengths.TorsKer ∧ Formalism.KernelCokernelLengths.RowDJoint ∧ Formalism.KernelCokernelLengths.LemmaDJoint ∧ Formalism.KernelCokernelLengths.CokerTors) ∧
    (Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.HCoef ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ExpBound ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.MaxZeroExponentInequality ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.TwoIntervalValuationSumBound ∧
      Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.LemmaGVal ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.LemmaGIdeal ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.RamifiedValuationInequality ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.LenPi0 ∧
      Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColChain ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.SubGen ∧ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAssembly) ∧
    (Formalism.TruncatedSeriesCounting.R9.LengthQuotientLeOfPowSMul ∧ Formalism.TruncatedSeriesCounting.R9.CancelQ ∧ Formalism.TruncatedSeriesCounting.R9.CancelC ∧ Formalism.TruncatedSeriesCounting.R9.TruncZero) ∧
    (Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.FirstRelationTorsion ∧ Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.FirstRelationModule ∧ Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.SecondRelationTorsion ∧ Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.GapG ∧
      Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.RRVal ∧ Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.ExponentChainBound ∧ Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.NumC) := by sorry
