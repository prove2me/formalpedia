-- Prove2me | Theorems.hex_c1.hex_52.Thm_DiscreteGroups_sglob_LConvU_dominant_conj
-- name    : DiscreteGroups.sglob.LConvU.dominant_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:16:44.528226+00:00
-- url     : https://prove2.me/theorems/c152eb6a-bd53-5653-be7e-92cf5250a4ef
-- title:
--   LConv U: dominant conj
-- statement:
--   The LConv U construction uses the dominant conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L96-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L96-L133

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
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
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem DiscreteGroups.sglob.LConvU.dominant_conj {r : ℕ} (hr : 1 ≤ r) {μ ν : Fin n → ℤ} (hμ : IsDominant μ)
    (hν : IsDominant ν) {κ : GL (Fin n) F} (hκ : κ ∈ GLnLocal.congruenceSubgroup F n r) :
    ∃ a ∈ GLnLocal.congruenceSubgroup F n r, ∃ b ∈ GLnLocal.congruenceSubgroup F n r,
      ∃ c ∈ GLnLocal.congruenceSubgroup F n r,
        diagPow F n μ * κ * diagPow F n ν = a * (diagPow F n μ * diagPow F n ν) * b * c := by sorry
