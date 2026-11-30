-- Prove2me | Theorems.hex_b8.hex_99.Thm_Formalism_L2_Pj_sepX
-- name    : Formalism.L2.Pj.sepX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:15:09.291313+00:00
-- url     : https://prove2.me/theorems/b8997b1b-0027-59c1-8599-bca34be59047
-- title:
--   Pj: sep X
-- statement:
--   The Pj construction uses the sep X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecSep.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecSep.lean#L11-L18

import Definitions.hex_03.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecCut
import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem Formalism.L2.Pj.sepX (Xo : Moduli Dw l) : SepXSt Xo := by sorry
