-- Prove2me | Theorems.hex_b2.hex_14.Thm_Formalism_L2_mem_cc_iff_pts
-- name    : Formalism.L2.mem_cc_iff_pts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:01.140966+00:00
-- url     : https://prove2.me/theorems/b214db93-83e5-5d8d-be6d-32f8741f72dc
-- title:
--   L2: mem cc iff pts
-- statement:
--   The L2 construction uses the mem cc iff pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L122-L133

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

theorem Formalism.L2.mem_cc_iff_pts (i : D.nd.Loc) (f : D.nd.T i) :
    f ∈ D.nd.cc i ↔ ∀ φ : D.nd.T i →ₐ[D.nd.O i] D.nd.O i,
      (ptsNd D i).symm φ ∉ Formalism.MainNotions.N.ZN D.nd D.naut i → φ f = 0 := by sorry
