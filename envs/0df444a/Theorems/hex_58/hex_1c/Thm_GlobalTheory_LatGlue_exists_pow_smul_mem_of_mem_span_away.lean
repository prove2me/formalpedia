-- Prove2me | Theorems.hex_58.hex_1c.Thm_GlobalTheory_LatGlue_exists_pow_smul_mem_of_mem_span_away
-- name    : GlobalTheory.LatGlue.exists_pow_smul_mem_of_mem_span_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:31.171603+00:00
-- url     : https://prove2.me/theorems/581c92d1-af3a-58e8-8127-4dd46737e27e
-- title:
--   Lat Glue: exists pow smul mem of mem span away
-- statement:
--   The Lat Glue construction uses the exists pow smul mem of mem span away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmoduleMembershipLocal.lean#L13-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmoduleMembershipLocal.lean#L13-L59

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmoduleMembershipLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.exists_pow_smul_mem_of_mem_span_away {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (r : A)
    [IsLocalization.Away r B] {h : ℕ} (T : Submodule A (Fin h → A)) (v : Fin h → A)
    (hv : piMap (algebraMap A B) (Fin h) v ∈
      Submodule.span B (piMap (algebraMap A B) (Fin h) '' (T : Set (Fin h → A)))) :
    ∃ n : ℕ, r ^ n • v ∈ T := by sorry
