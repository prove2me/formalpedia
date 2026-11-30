-- Prove2me | Theorems.hex_93.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:20.976752+00:00
-- url     : https://prove2.me/theorems/934c8439-67cf-4ee1-9bbe-e2ebc4f5f94d
-- title:
--   P2 M Global Theory Companion Theory Unit FL charpoly incl  01c963b55fca: P2 M Global Theory Companion Theory Unit FL charpoly incl  01c963b55fca
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL charpoly incl  01c963b55fca construction uses the P2 M Global Theory Companion Theory Unit FL charpoly incl  01c963b55fca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L181-L184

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

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca {n : ℕ} (γ : GL (Fin n) k) :
    ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
      ((γ : Matrix (Fin n) (Fin n) k).charpoly).map (algebraMap k E) := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«charpoly_incl'» := P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca
