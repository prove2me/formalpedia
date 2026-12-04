-- Prove2me | Theorems.hex_8a.hex_c4.Thm_GlobalTheory_InertFrameSympl_evW_incA
-- name    : GlobalTheory.InertFrameSympl.evW_incA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:54:44.12577+00:00
-- url     : https://prove2.me/theorems/8ac458cf-28d2-5792-88f8-785fd42e7e5c
-- title:
--   Inert Frame Sympl: ev W inc A
-- statement:
--   The Inert Frame Sympl construction uses the ev W inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymplecticFormInertSupportedPointsAntidiagonal.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymplecticFormInertSupportedPointsAntidiagonal.lean#L44-L47

import Mathlib
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Definitions.hex_52.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplecticFormInertSupportedPointsAntidiagonal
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.InertFrameLoc
open GlobalTheory GlobalTheory.InertFrameSympl
open Formalism.UG (cT cT_mul cT_one antiJ)
open GlobalTheory.InertFrameLoc
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : IsInertAt D.host.F D.host.E v w} {h : w.under (𝓞 D.host.F) = v}

theorem GlobalTheory.InertFrameSympl.evW_incA (a : D.host.E) : evW hw h (incA D a) = algebraMap D.host.E _ a := by sorry
