-- Prove2me | Theorems.hex_5c.hex_1e.Thm_GlobalTheory_T_cuspidal_satake_almost_all
-- name    : GlobalTheory.T.cuspidal_satake_almost_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:54:25.686681+00:00
-- url     : https://prove2.me/theorems/5c1e3513-c039-5f85-818c-b8068e5a9370
-- title:
--   T: cuspidal satake almost all
-- statement:
--   The T construction uses the cuspidal satake almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSatakeAlmostAllStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSatakeAlmostAllStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_94.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_satake_almost_all : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}, ∀ (π : CuspSub E a), ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat w B := by sorry
