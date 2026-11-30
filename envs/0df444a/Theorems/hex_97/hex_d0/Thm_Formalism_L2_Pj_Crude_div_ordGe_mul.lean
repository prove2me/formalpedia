-- Prove2me | Theorems.hex_97.hex_d0.Thm_Formalism_L2_Pj_Crude_div_ordGe_mul
-- name    : Formalism.L2.Pj.Crude.div_ordGe_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:41:30.295969+00:00
-- url     : https://prove2.me/theorems/97d0344b-8ace-44da-ac9e-d3bde44dbf7d
-- title:
--   Crude: div ord Ge mul
-- statement:
--   The Crude construction uses the div ord Ge mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeDiv.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeDiv.lean#L38-L50

import Definitions.hex_52.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeBase
import Definitions.hex_ad.hex_73.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.Crude
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {k : Type} [CommRing k] {d n : ℕ}

theorem Formalism.L2.Pj.Crude.div_ordGe_mul {a b : ℕ} {f g : PS k n d} (hf : OrdGe a f) (hg : OrdGe b g) : OrdGe (a + b) (f * g) := by sorry
