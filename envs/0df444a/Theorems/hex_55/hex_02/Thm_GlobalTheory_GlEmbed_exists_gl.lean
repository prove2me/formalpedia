-- Prove2me | Theorems.hex_55.hex_02.Thm_GlobalTheory_GlEmbed_exists_gl
-- name    : GlobalTheory.GlEmbed.exists_gl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:58:46.904695+00:00
-- url     : https://prove2.me/theorems/55027a20-f2ff-5a9c-bb9f-d648fc7f8675
-- title:
--   Gl Embed: exists gl
-- statement:
--   The Gl Embed construction uses the exists gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L212-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L212-L242

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {D : D7}

theorem GlobalTheory.GlEmbed.exists_gl (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k) (S : HSp D) (n : Type) [Fintype n] [DecidableEq n] (b : Matrix (Fin S.rank) n k)
    (b' : Matrix n (Fin S.rank) k) : b * b' = 1 → b' * b = 1 →
    ∃ gl : GL n k →* GA D S, (∀ g, SuppAt p.e S (gl g)) ∧ ∀ g, (mt S (gl g)).map p.pr = b * g.val * b' := by sorry
