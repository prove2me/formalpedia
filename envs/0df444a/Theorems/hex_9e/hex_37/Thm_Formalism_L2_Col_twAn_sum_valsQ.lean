-- Prove2me | Theorems.hex_9e.hex_37.Thm_Formalism_L2_Col_twAn_sum_valsQ
-- name    : Formalism.L2.Col.twAn_sum_valsQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:18:22.693351+00:00
-- url     : https://prove2.me/theorems/9e372af8-3862-5cba-b135-069933dbbdc3
-- title:
--   Col: tw An sum vals Q
-- statement:
--   The Col construction uses the tw An sum vals Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L295-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L295-L315

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Col.twAn_sum_valsQ {q A B : ℕ} (hq : (q : E) ≠ 0) (G : (ι → E) → K) :
    ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A B), G t =
      ∑ k : ι → Fin (q ^ (A + B)), G (fun f => twAnPhi q A (k f)) := by sorry
