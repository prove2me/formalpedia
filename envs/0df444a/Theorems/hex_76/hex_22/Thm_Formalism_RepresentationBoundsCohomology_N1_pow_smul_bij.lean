-- Prove2me | Theorems.hex_76.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N1_pow_smul_bij
-- name    : Formalism.RepresentationBoundsCohomology.N1.pow_smul_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:20:52.164256+00:00
-- url     : https://prove2.me/theorems/76223465-3eca-5da3-995b-b366a7b257ce
-- title:
--   N1: pow smul bij
-- statement:
--   The N1 construction uses the pow smul bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/SaturationIntersectionHolds.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/SaturationIntersectionHolds.lean#L16-L24

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Definitions.hex_b1.hex_9c.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_SaturationIntersectionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset

theorem Formalism.RepresentationBoundsCohomology.N1.pow_smul_bij {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (t : R)
    (h : Function.Bijective (fun x : P => t • x)) (j : ℕ) :
    Function.Bijective (fun x : P => t ^ j • x) := by sorry
