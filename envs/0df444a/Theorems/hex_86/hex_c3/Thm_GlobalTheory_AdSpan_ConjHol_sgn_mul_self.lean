-- Prove2me | Theorems.hex_86.hex_c3.Thm_GlobalTheory_AdSpan_ConjHol_sgn_mul_self
-- name    : GlobalTheory.AdSpan.ConjHol.sgn_mul_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:24.596122+00:00
-- url     : https://prove2.me/theorems/86c35fed-ef35-53a6-8d6b-aa8add518c61
-- title:
--   Conj Hol: sgn mul self
-- statement:
--   The Conj Hol construction uses the sgn mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivConjFrameToRealLieLoweringOperatorEqZero.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivConjFrameToRealLieLoweringOperatorEqZero.lean#L36-L38

import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_04.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivConjFrameToRealLieLoweringOperatorEqZero
import Theorems.hex_1c.hex_4c.Thm_GlobalTheory_FlagGS_sgn_mul_self
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_HolRead_Holo_sgn_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ConjHol
open GlobalTheory.HolRead GlobalTheory.HolRead.AdExt GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies

theorem GlobalTheory.AdSpan.ConjHol.sgn_mul_self (p a : ℕ) : (sgn p a : ℝ) * sgn p a = 1 := by sorry
