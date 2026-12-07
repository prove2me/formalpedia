-- Prove2me | Theorems.hex_99.hex_a7.Thm_GlobalTheory_T_lubin_tate_endomorphism_series_exists
-- name    : GlobalTheory.T.lubin_tate_endomorphism_series_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:22.152081+00:00
-- url     : https://prove2.me/theorems/99a74262-c596-5f81-b654-0d867e53852e
-- title:
--   T: lubin tate endomorphism series exists
-- statement:
--   The T construction uses the lubin tate endomorphism series exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateEndomorphismSeriesExistsStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateEndomorphismSeriesExistsStatement.lean#L11-L14

import Mathlib
import Definitions.hex_96.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExists
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExistsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lubin_tate_endomorphism_series_exists : ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π → ∀ a : ↥(OL K),
    ∃ φ : PowerSeries ↥(OL K), PowerSeries.constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ = a ∧
      PowerSeries.subst φ (ltSeries π) = PowerSeries.subst (ltSeries π) φ := by sorry
