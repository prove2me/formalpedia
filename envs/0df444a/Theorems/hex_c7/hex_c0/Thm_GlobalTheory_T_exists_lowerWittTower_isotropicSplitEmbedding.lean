-- Prove2me | Theorems.hex_c7.hex_c0.Thm_GlobalTheory_T_exists_lowerWittTower_isotropicSplitEmbedding
-- name    : GlobalTheory.T.exists_lowerWittTower_isotropicSplitEmbedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:05:02.817694+00:00
-- url     : https://prove2.me/theorems/c7c05224-6102-5d26-a30c-c374d202fae5
-- title:
--   T: exists lower Witt Tower isotropic Split Embedding
-- statement:
--   The T construction uses the exists lower Witt Tower isotropic Split Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowerWittTowerIsotropicSplitEmbeddingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowerWittTowerIsotropicSplitEmbeddingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowerWittTowerIsotropicSplitEmbedding
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_19.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LoweredSignatureVanishing
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowerWittTowerIsotropicSplitEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lowerWittTower_isotropicSplitEmbedding : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (_M : DSModel V S) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C → ∃ (V' : HSp D) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B ∧ GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing.SigLowered S r V' := by sorry
