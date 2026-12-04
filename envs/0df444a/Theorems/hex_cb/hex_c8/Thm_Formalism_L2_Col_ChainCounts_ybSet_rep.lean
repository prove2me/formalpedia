-- Prove2me | Theorems.hex_cb.hex_c8.Thm_Formalism_L2_Col_ChainCounts_ybSet_rep
-- name    : Formalism.L2.Col.ChainCounts.ybSet_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:56.447339+00:00
-- url     : https://prove2.me/theorems/cbc88ae0-14c8-5b54-b1f8-00dbd3f85c76
-- title:
--   Chain Counts: yb Set rep
-- statement:
--   The Chain Counts construction uses the yb Set rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L487-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L487-L518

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

theorem Formalism.L2.Col.ChainCounts.ybSet_rep (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) {Y : Set (Sp X.E n)}
    (hY : Y ∈ ybSet sel mu cst N) :
    (∀ P : rowSG Pr sel mu, ((qOf P.1 : ℕ) : X.E) • repY Y ∈ localization₂ P.1.asIdeal N) ∧
      Y = {z | z - repY Y ∈ locLat (rowSG Pr sel mu) N (fun P => if P.1 ∈ Pr.vGs then 0 else (cst.M : ℤ))} := by sorry
