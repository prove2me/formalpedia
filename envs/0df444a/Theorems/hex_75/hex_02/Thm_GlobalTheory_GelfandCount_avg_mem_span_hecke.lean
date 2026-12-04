-- Prove2me | Theorems.hex_75.hex_02.Thm_GlobalTheory_GelfandCount_avg_mem_span_hecke
-- name    : GlobalTheory.GelfandCount.avg_mem_span_hecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:52:14.72336+00:00
-- url     : https://prove2.me/theorems/7502fbcd-f219-578f-afd0-5ea98652571b
-- title:
--   Gelfand Count: avg mem span hecke
-- statement:
--   The Gelfand Count construction uses the avg mem span hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandPairIrreduciblePairingSymmetric.lean#L31-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandPairIrreduciblePairingSymmetric.lean#L31-L71

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUnique
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandPairIrreduciblePairingSymmetric
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GelfandLine
open GlobalTheory.PRep (fixed)
open GlobalTheory GlobalTheory.GelfandCount
variable {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GelfandCount.avg_mem_span_hecke (K : Subgroup G) [∀ g, Fintype (K ⧸ (stabSub K g).subgroupOf K)]
    (hFI : ∀ g, ((stabSub K g).subgroupOf K).FiniteIndex)
    (ρ : Representation ℂ G V) {x : V} (hx : ∀ k ∈ K, ρ k x = x) :
    ∀ w ∈ Submodule.span ℂ (Set.range fun g : G => ρ g x), ∃ H₀ : Subgroup K,
      H₀.FiniteIndex ∧ ∀ H : Subgroup K, H ≤ H₀ → H.FiniteIndex →
        ∑ᶠ q : K ⧸ H, ρ (q.out : G) w ∈ Submodule.span ℂ (Set.range fun g : G => heckeOp ρ K g x) := by sorry
