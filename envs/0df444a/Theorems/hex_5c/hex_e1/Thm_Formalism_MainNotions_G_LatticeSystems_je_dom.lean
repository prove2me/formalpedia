-- Prove2me | Theorems.hex_5c.hex_e1.Thm_Formalism_MainNotions_G_LatticeSystems_je_dom
-- name    : Formalism.MainNotions.G.LatticeSystems.je_dom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:08:53.000324+00:00
-- url     : https://prove2.me/theorems/5ce1787c-a9f7-4137-8b1a-27b520d56e25
-- title:
--   Lattice Systems: je dom
-- statement:
--   The Lattice Systems construction uses the je dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3050-L3051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3050-L3051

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

theorem Formalism.MainNotions.G.LatticeSystems.je_dom (G : GAtP p) (v : Fin G.P.nV) (s : Fin (G.P.n' v)) : Antitone (lamAt (G.P.lam0 v) s) := by sorry
