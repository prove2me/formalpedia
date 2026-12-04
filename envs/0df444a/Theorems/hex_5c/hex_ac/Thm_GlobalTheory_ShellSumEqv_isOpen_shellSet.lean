-- Prove2me | Theorems.hex_5c.hex_ac.Thm_GlobalTheory_ShellSumEqv_isOpen_shellSet
-- name    : GlobalTheory.ShellSumEqv.isOpen_shellSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:34:40.124258+00:00
-- url     : https://prove2.me/theorems/5cacd555-42e3-5fba-b9f4-eaee5ccd43eb
-- title:
--   Shell Sum Eqv: is Open shell Set
-- statement:
--   The Shell Sum Eqv construction uses the is Open shell Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShellSumEquivariantNonzero.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShellSumEquivariantNonzero.lean#L40-L51

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralShellsVanishBeyondPeriodRamifiedStatement
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_e7.hex_ea.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Cartan
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ShellSumEqv.isOpen_shellSet (ϖ : kˣ) {a : ℕ} (m : Fin a → ℤ) : IsOpen (shellSet ϖ m : Set (GL (Fin a) k)) := by sorry
