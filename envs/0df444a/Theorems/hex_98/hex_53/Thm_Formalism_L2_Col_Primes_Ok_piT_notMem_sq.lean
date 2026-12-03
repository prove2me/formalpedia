-- Prove2me | Theorems.hex_98.hex_53.Thm_Formalism_L2_Col_Primes_Ok_piT_notMem_sq
-- name    : Formalism.L2.Col.Primes.Ok.piT_notMem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:14.790708+00:00
-- url     : https://prove2.me/theorems/985393cc-1efa-5f87-b62d-ecd3e59d2382
-- title:
--   Ok: pi T not Mem sq
-- statement:
--   The Ok construction uses the pi T not Mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L662-L710
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L662-L710

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Primes
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.Primes.Ok.piT_notMem_sq (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vT u) :
    Pr.piT u ∉ P.asIdeal ^ 2 := by sorry
