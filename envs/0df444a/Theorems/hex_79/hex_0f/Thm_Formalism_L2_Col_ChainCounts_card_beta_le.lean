-- Prove2me | Theorems.hex_79.hex_0f.Thm_Formalism_L2_Col_ChainCounts_card_beta_le
-- name    : Formalism.L2.Col.ChainCounts.card_beta_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:54.019158+00:00
-- url     : https://prove2.me/theorems/790fa6ec-00a2-58a7-a7b1-0eefac885c10
-- title:
--   Chain Counts: card beta le
-- statement:
--   The Chain Counts construction uses the card beta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L461-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L461-L467

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))

theorem Formalism.L2.Col.ChainCounts.card_beta_le {Ch : Chars X Pr R.m} {G : ChGlob X R.m} {m2 : ℕ} (hL : ChIdx.Ok Ch sel mu cst L G m2) (hPr : Pr.Ok)
    (hU : UnifG Pr) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {i : ℕ} (hi : i < m2) :
    Fintype.card (L.β (i + 1)) ≤
      (Pr.g 0 * Pr.g 1) ^ (X.f * ((R.N (i + 1) + cOf R (i + 1)) * (R.N (i + 1) + cOf R (i + 1)))) := by sorry
