-- Prove2me | Theorems.hex_c1.hex_e0.Thm_Formalism_L2_AlgTh_jetAtSplit_of
-- name    : Formalism.L2.AlgTh.jetAtSplit_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:36:29.120192+00:00
-- url     : https://prove2.me/theorems/c1e044a6-2147-533d-9ef1-691debd8d150
-- title:
--   Alg Th: jet At Split of
-- statement:
--   The Alg Th construction uses the jet At Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L349-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L349-L601

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
open Formalism.L2.Th1.H (matH altE IsReps opU sumU alphaQ taylorMv relIdx)
open Formalism.L2.Ker (VCx DVar LamC BC AC HV alV embH volC repsOf desc derivAt0 jetC)
open Formalism.L2.Th1.GD (frameM)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)

theorem Formalism.L2.AlgTh.jetAtSplit_of (hC : SelfDualLatticeThetaPadicIntegrality) (f1 : KerIndForm) (f2 : RepsSplit) (f3 : HalfKill) (f4 : LiftKill) (f5 : HalfP)
    (f6 : CardSAB) (f7 : IdxPi) (f8 : TaylorJet) (f9 : LinSubDiag) : JetAtSplit := by sorry
