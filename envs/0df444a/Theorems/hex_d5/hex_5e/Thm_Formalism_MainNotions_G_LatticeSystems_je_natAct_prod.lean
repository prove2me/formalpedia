-- Prove2me | Theorems.hex_d5.hex_5e.Thm_Formalism_MainNotions_G_LatticeSystems_je_natAct_prod
-- name    : Formalism.MainNotions.G.LatticeSystems.je_natAct_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:37:51.845523+00:00
-- url     : https://prove2.me/theorems/d55e87e1-aacf-4d16-bd8a-2ad691538f00
-- title:
--   Lattice Systems: je nat Act prod
-- statement:
--   The Lattice Systems construction uses the je nat Act prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3176-L3191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3176-L3191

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

theorem Formalism.MainNotions.G.LatticeSystems.je_natAct_prod (G : GAtP p) (A : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (F : ∀ v, Pol G v) :
    G.P.natAct A (∏ v, G.P.vEmb v (F v)) = ∏ v, G.P.vEmb v (je_loc G v (A v) (F v)) := by sorry
