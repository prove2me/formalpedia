-- Prove2me | Theorems.hex_49.hex_4b.Thm_DiscreteGroups_sglob_LConvU_hop_diagPow_mul
-- name    : DiscreteGroups.sglob.LConvU.hop_diagPow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:27:40.48771+00:00
-- url     : https://prove2.me/theorems/494b8216-ebbf-50b0-9001-3b1a333aac00
-- title:
--   LConv U: hop diag Pow mul
-- statement:
--   The LConv U construction uses the hop diag Pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnif.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnif.lean#L20-L30

import Mathlib
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Definitions.hex_ce.hex_43.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan GroundTheory.Automorphic.Parabolic Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  (hρ : GroundTheory.Automorphic.IsSmooth ρ) {r : ℕ}
  (hKc : IsCompact (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
  (hKo : IsOpen (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
include hρ hKc hKo

theorem DiscreteGroups.sglob.LConvU.hop_diagPow_mul (hr : 1 ≤ r) {μ ν : Fin n → ℤ} (hμ : IsDominant μ) (hν : IsDominant ν) :
    hop ρ hρ hKc hKo (diagPow F n μ) * hop ρ hρ hKc hKo (diagPow F n ν) =
      hop ρ hρ hKc hKo (diagPow F n (μ + ν)) := by sorry
