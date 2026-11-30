-- Prove2me | Theorems.hex_b0.hex_80.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mapmap_one
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:20:48.468148+00:00
-- url     : https://prove2.me/theorems/b080fb4c-1f00-4161-9fcb-395b1bd9e983
-- title:
--   Torsion Bound Cyclotomic: mapmap one
-- statement:
--   The Torsion Bound Cyclotomic construction uses the mapmap one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L82-L84

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_one {As AA WC : Type} [CommRing As] [CommRing AA] [CommRing WC] (jA : As →+* AA)
    (ι : AA →+* WC) {r : ℕ} : (((1 : Matrix (Fin r) (Fin r) As)).map jA).map ι = 1 := by sorry
