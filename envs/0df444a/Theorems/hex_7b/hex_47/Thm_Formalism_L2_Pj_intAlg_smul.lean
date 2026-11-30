-- Prove2me | Theorems.hex_7b.hex_47.Thm_Formalism_L2_Pj_intAlg_smul
-- name    : Formalism.L2.Pj.intAlg_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:17.86991+00:00
-- url     : https://prove2.me/theorems/7b478f11-33c6-55e2-912f-672db2b03988
-- title:
--   Pj: int Alg smul
-- statement:
--   The Pj construction uses the int Alg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegularityR1ValuedPoints.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegularityR1ValuedPoints.lean#L28-L34

import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_e0.hex_d4.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTieA
import Definitions.hex_6e.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR1ValuedPoints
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.intAlg_smul (a : 𝓞 c.F) {f : Rul Xo c} (hf : IntAlg f) : IntAlg (a • f) := by sorry
