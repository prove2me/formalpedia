-- Prove2me | Theorems.hex_5d.hex_5b.Thm_Formalism_L2_Col_thetaOpen_top
-- name    : Formalism.L2.Col.thetaOpen_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:01:17.711152+00:00
-- url     : https://prove2.me/theorems/5d5bfaa0-28fc-54dd-ae1f-dc4c276f5f40
-- title:
--   Col: theta Open top
-- statement:
--   The Col construction uses the theta Open top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQThetaOpen.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQThetaOpen.lean#L19-L21

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}

theorem Formalism.L2.Col.thetaOpen_top (Q : Finset (HeightOneSpectrum (𝓞 E))) : ThetaOpen (LevQFam.top E K n Q) := by sorry
