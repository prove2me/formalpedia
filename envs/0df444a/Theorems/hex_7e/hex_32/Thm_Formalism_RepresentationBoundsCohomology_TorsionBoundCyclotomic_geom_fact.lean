-- Prove2me | Theorems.hex_7e.hex_32.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_geom_fact
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.geom_fact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:14:30.667331+00:00
-- url     : https://prove2.me/theorems/7e324320-cc28-4891-95ed-5660f97535f0
-- title:
--   Torsion Bound Cyclotomic: geom fact
-- statement:
--   The Torsion Bound Cyclotomic construction uses the geom fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/GeomFact.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/GeomFact.lean#L53-L63

import Definitions.hex_94.hex_82.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatCharSum
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_12.hex_77.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_GeomFact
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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.geom_fact {R : Type} [CommRing R] (x : R) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), x ^ k
      = (∑ k ∈ Finset.range a, x ^ k) * ∑ k ∈ Finset.range b, (x ^ a) ^ k := by sorry
