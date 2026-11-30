-- Prove2me | Theorems.hex_98.hex_49.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_map_smul_hom
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.map_smul_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:16:33.701789+00:00
-- url     : https://prove2.me/theorems/9849d6af-f73a-47ce-ae70-70634602bb05
-- title:
--   Torsion Bound Cyclotomic: map smul hom
-- statement:
--   The Torsion Bound Cyclotomic construction uses the map smul hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MapmapSubOne.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MapmapSubOne.lean#L10-L12

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.map_smul_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) : (c • M).map f = f c • M.map f := by sorry
