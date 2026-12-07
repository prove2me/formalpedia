-- Prove2me | Theorems.hex_a2.hex_5b.Thm_GlobalTheory_FinPtUnique_eq_of_isFinPt
-- name    : GlobalTheory.FinPtUnique.eq_of_isFinPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:50:32.489693+00:00
-- url     : https://prove2.me/theorems/a25b9ea0-e414-55fd-9d62-8223d26baa06
-- title:
--   Fin Pt Unique: eq of is Fin Pt
-- statement:
--   The Fin Pt Unique construction uses the eq of is Fin Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfIsFiniteAdelicPointSame.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfIsFiniteAdelicPointSame.lean#L19-L30

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_0c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommute
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfIsFiniteAdelicPointSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPtUnique

theorem GlobalTheory.FinPtUnique.eq_of_isFinPt : ∀ {D : D7} (V : HSp D) {n : ℕ} (g g' : GA D V) (x : Formalism.MainNotions.StandardLatticesGL3.GA D n),
    IsFinPt V g x → IsFinPt V g' x → g = g' := by sorry
