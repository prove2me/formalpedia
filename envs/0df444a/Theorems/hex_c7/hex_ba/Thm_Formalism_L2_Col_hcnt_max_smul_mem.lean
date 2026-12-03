-- Prove2me | Theorems.hex_c7.hex_ba.Thm_Formalism_L2_Col_hcnt_max_smul_mem
-- name    : Formalism.L2.Col.hcnt_max_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:50.356958+00:00
-- url     : https://prove2.me/theorems/c7ba308c-399d-57bf-a310-367811f29f16
-- title:
--   Col: hcnt max smul mem
-- statement:
--   The Col construction uses the hcnt max smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L152-L160

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.hcnt_max_smul_mem (Q : HeightOneSpectrum (𝓞 E)) {N : Submodule (𝓞 E) (Sp E n)} {r : Ow Q}
    (hr : r ∈ IsLocalRing.maximalIdeal (Ow Q)) {y : Sp E n} (hy : y ∈ atW Q N) :
    r • y ∈ atW Q (Q.asIdeal • N) := by sorry
