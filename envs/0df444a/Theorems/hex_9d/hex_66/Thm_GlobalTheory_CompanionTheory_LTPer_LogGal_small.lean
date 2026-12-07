-- Prove2me | Theorems.hex_9d.hex_66.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_small
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:10.181461+00:00
-- url     : https://prove2.me/theorems/9d66dc9c-977d-5017-892a-cfde96cc9c3f
-- title:
--   Log Gal: small
-- statement:
--   The Log Gal construction uses the small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L328-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L328-L342

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.small {J : Ideal B} {P x y w s u : B} {c m n e d : ℕ} (hϖ : ϖ ∈ S)
    (hP : ϖ ^ n * P = 1) (hs : s ∈ S) (hu : u ∈ S) (hw : w ∈ S)
    (he : c + 2 * e = n + m + d)
    (hx : x - y ^ 2 * w - ϖ ^ (m + n) * s ∈ J) (hy : y - ϖ ^ e * u ∈ J) :
    Near S ϖ J m (ϖ ^ c * P * x) := by sorry
