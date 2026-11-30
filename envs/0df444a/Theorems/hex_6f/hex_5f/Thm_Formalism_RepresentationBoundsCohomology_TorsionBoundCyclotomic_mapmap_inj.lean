-- Prove2me | Theorems.hex_6f.hex_5f.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mapmap_inj
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:03:36.355365+00:00
-- url     : https://prove2.me/theorems/6f5fccca-0217-459b-836b-2838b3205f4f
-- title:
--   Torsion Bound Cyclotomic: mapmap inj
-- statement:
--   The Torsion Bound Cyclotomic construction uses the mapmap inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L76-L80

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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_inj {As AA WC : Type} [CommRing As] [CommRing AA] [CommRing WC] (jA : As →+* AA)
    (ι : AA →+* WC) (hinj : Function.Injective (fun a : As => ι (jA a))) {r : ℕ}
    {M M' : Matrix (Fin r) (Fin r) As} (h : (M.map jA).map ι = (M'.map jA).map ι) : M = M' := by sorry
