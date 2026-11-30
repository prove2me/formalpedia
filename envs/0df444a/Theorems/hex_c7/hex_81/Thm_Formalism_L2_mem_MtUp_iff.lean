-- Prove2me | Theorems.hex_c7.hex_81.Thm_Formalism_L2_mem_MtUp_iff
-- name    : Formalism.L2.mem_MtUp_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:32.20905+00:00
-- url     : https://prove2.me/theorems/c781cbac-50ce-5927-97d3-6f25e63d000d
-- title:
--   L2: mem Mt Up iff
-- statement:
--   The L2 construction uses the mem Mt Up iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L144-L147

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

theorem Formalism.L2.mem_MtUp_iff (i : D.nd.Loc) (y : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)) :
    y ∈ D.nd.MtUp i ↔ y ∈ D.nd.eigSum i (Formalism.MainNotions.N.ZgoodN D.nd D.naut i) ∧
      ∃ m ∈ D.nd.MtIn i, ∃ z ∈ D.nd.eigSum i (Formalism.MainNotions.N.ZgoodN D.nd D.naut i)ᶜ, m + z = y := by sorry
