-- Prove2me | Theorems.hex_95.hex_39.Thm_Formalism_L2_TwC_coe_pDC
-- name    : Formalism.L2.TwC.coe_pDC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:44:28.61802+00:00
-- url     : https://prove2.me/theorems/9539863f-aefa-51c7-b9e2-e3b7f0bc7843
-- title:
--   Tw C: coe p DC
-- statement:
--   The Tw C construction uses the coe p DC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwDefs.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwDefs.lean#L47-L51

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions
open scoped NNReal
open Formalism Formalism.L2 Formalism.L2.TwC

theorem Formalism.L2.TwC.coe_pDC {R : Ranks} (H : Host R) (l : ℕ) :
    (pDC H l : Set (HeightOneSpectrum (𝓞 H.E))) = placesOver H.E (if l = H.pde then H.pde' else H.pde) := by sorry
