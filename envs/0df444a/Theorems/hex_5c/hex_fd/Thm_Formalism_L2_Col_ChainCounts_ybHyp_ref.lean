-- Prove2me | Theorems.hex_5c.hex_fd.Thm_Formalism_L2_Col_ChainCounts_ybHyp_ref
-- name    : Formalism.L2.Col.ChainCounts.ybHyp_ref
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:16.904492+00:00
-- url     : https://prove2.me/theorems/5cfdc2c0-fd2a-5921-a21b-21ede0cc3a72
-- title:
--   Chain Counts: yb Hyp ref
-- statement:
--   The Chain Counts construction uses the yb Hyp ref property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L739-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L739-L742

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

theorem Formalism.L2.Col.ChainCounts.ybHyp_ref (hX : X.Ok) (hPr : Pr.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {Ch : Chars X Pr R.m}
    {G : ChGlob X R.m} {m2 : ℕ} (hL : ChIdx.Ok Ch sel mu cst L G m2) (u : Pr.Word) (b : L.β (m2 + 1)) :
    YbHyp (R := R) sel mu cst L u m2 b := by sorry
