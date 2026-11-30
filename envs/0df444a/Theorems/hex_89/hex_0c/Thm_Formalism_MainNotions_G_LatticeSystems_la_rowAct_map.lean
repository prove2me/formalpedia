-- Prove2me | Theorems.hex_89.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_la_rowAct_map
-- name    : Formalism.MainNotions.G.LatticeSystems.la_rowAct_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:23:58.337052+00:00
-- url     : https://prove2.me/theorems/890ce96f-07e0-438c-88e7-e2ee50b94f7f
-- title:
--   Lattice Systems: la row Act map
-- statement:
--   The Lattice Systems construction uses the la row Act map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1474-L1484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1474-L1484

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.la_rowAct_map {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k n : ℕ}
    (U : Matrix (Fin k) (Fin k) O) (f : MvPolynomial (Fin k × Fin n) O) :
    rowAct Kf (U.map (algebraMap O Kf)) (map (algebraMap O Kf) f) = map (algebraMap O Kf) (rowAct O U f) := by sorry
