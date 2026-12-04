-- Prove2me | Theorems.hex_bb.hex_ec.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_measurableSet_Sx
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.measurableSet_Sx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:00:19.869513+00:00
-- url     : https://prove2.me/theorems/bbeca495-e1ae-577b-8000-41e2c58a7d3c
-- title:
--   Sh Nu: measurable Set Sx
-- statement:
--   The Sh Nu construction uses the measurable Set Sx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L86-L97

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.measurableSet_Sx {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)} (h₁ : IsCO L₁) (h₂ : IsCO L₂)
    (B : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) : MeasurableSet (Sx L₁ L₂ B) := by sorry
