-- Prove2me | Theorems.hex_c9.hex_44.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO_lat
-- name    : Formalism.MainNotions.G.LatticeSystems.je_extO_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:08:57.492971+00:00
-- url     : https://prove2.me/theorems/c944ee7a-9870-49d1-97d1-69dada8c18fa
-- title:
--   Lattice Systems: je ext O lat
-- statement:
--   The Lattice Systems construction uses the je ext O lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3038-L3041
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3038-L3041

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

theorem Formalism.MainNotions.G.LatticeSystems.je_extO_lat (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    IsLattice G.O (extO G.O (G.P.ι v) (G.P.σ v) s Lv) := by sorry
