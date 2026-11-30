-- Prove2me | Theorems.hex_9d.hex_a8.Thm_Formalism_L2_vdel_eq
-- name    : Formalism.L2.vdel_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:09.380304+00:00
-- url     : https://prove2.me/theorems/9da8907d-51cd-5c1d-ba54-3320deea1672
-- title:
--   L2: vdel eq
-- statement:
--   The L2 construction uses the vdel eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L160-L164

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

theorem Formalism.L2.vdel_eq (i : D.nd.Loc) : D.nd.vdel i = ∑ k ∈ Finset.Ioo 0 D.R.t,
    (((max 1 (D.host.QS.factorization (D.nd.l i)) : ℕ) : ℚ) + (padicValNat (D.nd.l i) k : ℚ)) := by sorry
