-- Prove2me | Theorems.hex_70.hex_cf.Thm_Formalism_L2_Col_tauOfC_pullW
-- name    : Formalism.L2.Col.tauOfC_pullW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:33.48215+00:00
-- url     : https://prove2.me/theorems/70cfdfab-13fd-5405-a04c-10d7d730412e
-- title:
--   Col: tau Of C pull W
-- statement:
--   The Col construction uses the tau Of C pull W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L237-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L237-L239

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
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
variable {X : Fields} {Pr : Primes X}
variable [Nonempty X.Tau]

theorem Formalism.L2.Col.tauOfC_pullW (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (τ : X.Tau)
    (h : pullW τ w ∈ Pr.vT u) : tauOfC w (pullW τ w) = τ := by sorry
