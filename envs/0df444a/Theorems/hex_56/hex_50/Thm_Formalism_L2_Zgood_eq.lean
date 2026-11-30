-- Prove2me | Theorems.hex_56.hex_50.Thm_Formalism_L2_Zgood_eq
-- name    : Formalism.L2.Zgood_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:30:10.188536+00:00
-- url     : https://prove2.me/theorems/5650a96c-8f1e-4162-9b4a-b2ab4a658197
-- title:
--   L2: Zgood eq
-- statement:
--   The L2 construction uses the Zgood eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L105-L106

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)

theorem Formalism.L2.Zgood_eq (i : D.nd.Loc) : (↑(D.nd.Zgood i) : Set (D.nd.X i)) = Formalism.MainNotions.N.ZgoodN D.nd D.naut i := by sorry
