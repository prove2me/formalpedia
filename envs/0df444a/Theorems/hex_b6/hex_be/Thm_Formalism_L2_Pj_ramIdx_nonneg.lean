-- Prove2me | Theorems.hex_b6.hex_be.Thm_Formalism_L2_Pj_ramIdx_nonneg
-- name    : Formalism.L2.Pj.ramIdx_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:59.557641+00:00
-- url     : https://prove2.me/theorems/b6be79d6-9fb6-5c30-a574-9e1a9ab8e1ff
-- title:
--   Pj: ram Idx nonneg
-- statement:
--   The Pj construction uses the ram Idx nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegularityR1ValuedPoints.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegularityR1ValuedPoints.lean#L52-L63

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

theorem Formalism.L2.Pj.ramIdx_nonneg {Ω : Type} [Field Ω] [Algebra c.F Ω] {v : AddValuation Ω (WithTop ℤ)}
    {la : HeightOneSpectrum (𝓞 c.F)} (ho : IsOver (K := c.F) v la) : 0 ≤ ramIdx (K := c.F) v la := by sorry
