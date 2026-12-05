-- Prove2me | Theorems.hex_51.hex_03.Thm_GlobalTheory_ShellSumEqv_shell_eq_mul
-- name    : GlobalTheory.ShellSumEqv.shell_eq_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:36:57.92787+00:00
-- url     : https://prove2.me/theorems/5103a5c8-5101-5621-84e7-bbaad14de1a9
-- title:
--   Shell Sum Eqv: shell eq mul
-- statement:
--   The Shell Sum Eqv construction uses the shell eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShellSumEquivariantNonzero.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShellSumEquivariantNonzero.lean#L140-L147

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
variable [MeasurableSpace k] [BorelSpace k]
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}

theorem GlobalTheory.ShellSumEqv.shell_eq_mul [BorelSpace k] {a : ℕ} (μ : Measure (GL (Fin a) k)) (φ : Matrix (Fin a) (Fin a) k → ℂ) (m : Fin a → ℤ)
    (w : ℂ) : shell μ ϖ ν w φ m = (∫ g in shellSet ϖ m, φ g.val * (ν (gdet g) : ℂ) ∂μ) *
      apow (gdet (diagGL fun i => ϖ ^ m i)) w := by sorry
