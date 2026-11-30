-- Prove2me | Theorems.hex_65.hex_9b.Thm_Formalism_L2_Pj_relab_injective
-- name    : Formalism.L2.Pj.relab_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:33:01.945127+00:00
-- url     : https://prove2.me/theorems/659bf0d9-e22a-5ac8-8db6-2dcf91a078b5
-- title:
--   Pj: relab injective
-- statement:
--   The Pj construction uses the relab injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefC.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefC.lean#L12-L16

import Definitions.hex_77.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefB
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem Formalism.L2.Pj.relab_injective (c : Coeff l) (σ : c.F →+* ℂ) : Function.Injective (relab c σ) := by sorry
