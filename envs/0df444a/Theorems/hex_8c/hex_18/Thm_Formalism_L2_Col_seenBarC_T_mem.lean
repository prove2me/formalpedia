-- Prove2me | Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
-- name    : Formalism.L2.Col.seenBarC.T_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:12.166213+00:00
-- url     : https://prove2.me/theorems/8c18d5e3-9c6d-5029-a12b-8ad384f3d66c
-- title:
--   seen Bar C: T mem
-- statement:
--   The seen Bar C construction uses the T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L156-L159

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem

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

theorem Formalism.L2.Col.seenBarC.T_mem (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} {w : HeightOneSpectrum (𝓞 X.K)} (h : seenBarC Pr u w) :
    (Pr.T u : 𝓞 X.K) ∈ w.asIdeal := by sorry
