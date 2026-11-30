-- Prove2me | Theorems.hex_57.hex_6c.Thm_Formalism_L2_PjFree_isNormOn_supC
-- name    : Formalism.L2.PjFree.isNormOn_supC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:46:58.235382+00:00
-- url     : https://prove2.me/theorems/576cc611-a7b8-48a2-bf63-1ff6299cdc13
-- title:
--   Pj Free: is Norm On sup C
-- statement:
--   The Pj Free construction uses the is Norm On sup C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormsFree.lean#L138-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormsFree.lean#L138-L150

import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_c7.hex_3b.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtFree
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PjFree
open Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c U}

theorem Formalism.L2.PjFree.isNormOn_supC (x : ℝ) (h : SupDef Xo c U) {a n} (hd : Dom a n) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) :
    IsNormOn (cusp Xo c U a n) σ (supC Xo c U x σ a n) := by sorry
