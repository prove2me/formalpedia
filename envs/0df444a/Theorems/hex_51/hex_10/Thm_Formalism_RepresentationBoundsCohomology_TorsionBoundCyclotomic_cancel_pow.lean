-- Prove2me | Theorems.hex_51.hex_10.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cancel_pow
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cancel_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:48.213621+00:00
-- url     : https://prove2.me/theorems/51107cc7-b34f-4334-aa6e-184946c8fe3a
-- title:
--   Torsion Bound Cyclotomic: cancel pow
-- statement:
--   The Torsion Bound Cyclotomic construction uses the cancel pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean#L67-L77

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cancel_pow {WC : Type} [CommRing WC] (t : WC) (ht : ∀ a : WC, t * a = 0 → a = 0) (n : ℕ) {r : ℕ}
    (M M' : Matrix (Fin r) (Fin r) WC) (h : t ^ n • M = t ^ n • M') : M = M' := by sorry
