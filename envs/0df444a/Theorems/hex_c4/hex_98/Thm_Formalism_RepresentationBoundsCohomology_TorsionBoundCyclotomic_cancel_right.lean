-- Prove2me | Theorems.hex_c4.hex_98.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cancel_right
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cancel_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:02:23.81243+00:00
-- url     : https://prove2.me/theorems/c4983a4d-bc36-4f7b-87a4-1b28f3251120
-- title:
--   Torsion Bound Cyclotomic: cancel right
-- statement:
--   The Torsion Bound Cyclotomic construction uses the cancel right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L86-L90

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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cancel_right {WC : Type} [CommRing WC] {r : ℕ} {Xx Xi A B : Matrix (Fin r) (Fin r) WC}
    (h1 : Xx * Xi = 1) (h : A * Xx = B * Xx) : A = B := by sorry
