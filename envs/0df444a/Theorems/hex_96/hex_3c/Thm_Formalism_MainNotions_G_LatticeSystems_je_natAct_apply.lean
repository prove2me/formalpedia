-- Prove2me | Theorems.hex_96.hex_3c.Thm_Formalism_MainNotions_G_LatticeSystems_je_natAct_apply
-- name    : Formalism.MainNotions.G.LatticeSystems.je_natAct_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:16.168617+00:00
-- url     : https://prove2.me/theorems/963c5c2a-1def-5c8a-bf76-d02930277487
-- title:
--   Lattice Systems: je nat Act apply
-- statement:
--   The Lattice Systems construction uses the je nat Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3172-L3174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3172-L3174

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.je_natAct_apply (G : GAtP p) (A : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (x : G.P.Xsp) :
    G.P.natAct A x = (∏ v, ∏ s, (je_g G v (A v) s).det ^ (-(lamAt (G.P.lam0 v) s (Fin.last G.P.m)))) •
      G.P.subst (fun v s => G.P.gPos v s ((A v)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v))) x := by sorry
