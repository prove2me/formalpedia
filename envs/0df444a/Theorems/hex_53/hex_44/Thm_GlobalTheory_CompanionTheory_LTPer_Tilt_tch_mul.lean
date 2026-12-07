-- Prove2me | Theorems.hex_53.hex_44.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_tch_mul
-- name    : GlobalTheory.CompanionTheory.LTPer.Tilt.tch_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:13.841326+00:00
-- url     : https://prove2.me/theorems/5344d042-da0f-5fd1-88da-b6f0996f3b03
-- title:
--   Tilt: tch mul
-- statement:
--   The Tilt construction uses the tch mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L72-L73

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LTPer.Tilt.tch_mul (x y : Tl l) : tch l (x * y) = tch l x * tch l y := by sorry
