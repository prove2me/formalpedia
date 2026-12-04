-- Prove2me | Theorems.hex_80.hex_55.Thm_Formalism_L2_Col_pullW_bar_bijective
-- name    : Formalism.L2.Col.pullW_bar_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:26:12.219326+00:00
-- url     : https://prove2.me/theorems/8055135f-6aca-5ad8-8d51-91ab01ad8385
-- title:
--   Col: pull W bar bijective
-- statement:
--   The Col construction uses the pull W bar bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L174-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L174-L187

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

theorem Formalism.L2.Col.pullW_bar_bijective (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (h : seenBarC Pr u w) :
    Function.Bijective fun τ : X.Tau =>
      (⟨conjPrime₂ (pullW τ w), (conjP_pullW_mem_vT_iff hPr u τ w).2 (h τ)⟩ : {P // P ∈ Pr.vT u}) := by sorry
