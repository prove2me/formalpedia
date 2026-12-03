-- Prove2me | Theorems.hex_a5.hex_85.Thm_Formalism_L2_Col_Primes_Ok_absNorm_piT
-- name    : Formalism.L2.Col.Primes.Ok.absNorm_piT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:05.69192+00:00
-- url     : https://prove2.me/theorems/a585dd07-217d-5a91-afcd-6f9b3b9b6f2d
-- title:
--   Ok: abs Norm pi T
-- statement:
--   The Ok construction uses the abs Norm pi T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L650-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L650-L660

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

theorem Formalism.L2.Col.Primes.Ok.absNorm_piT (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) :
    Ideal.absNorm (Ideal.span {Pr.piT u}) = Pr.T u ^ X.f := by sorry
