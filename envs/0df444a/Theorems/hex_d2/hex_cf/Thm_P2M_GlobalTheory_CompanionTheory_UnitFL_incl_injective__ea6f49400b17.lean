-- Prove2me | Theorems.hex_d2.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:10.224149+00:00
-- url     : https://prove2.me/theorems/d2cf540e-68f3-4319-81ac-1573fb96146f
-- title:
--   P2 M Global Theory Companion Theory Unit FL incl injective  ea6f49400b17: P2 M Global Theory Companion Theory Unit FL incl injective  ea6f49400b17
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL incl injective  ea6f49400b17 construction uses the P2 M Global Theory Companion Theory Unit FL incl injective  ea6f49400b17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L294-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L294-L300

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17 {n : ℕ} :
    Function.Injective (incl : GL (Fin n) k → GL (Fin n) E) := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«incl_injective'» := P2M_GlobalTheory_CompanionTheory_UnitFL_incl_injective__ea6f49400b17
