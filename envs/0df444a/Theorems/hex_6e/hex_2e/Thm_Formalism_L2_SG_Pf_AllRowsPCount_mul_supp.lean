-- Prove2me | Theorems.hex_6e.hex_2e.Thm_Formalism_L2_SG_Pf_AllRowsPCount_mul_supp
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.mul_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:54.232201+00:00
-- url     : https://prove2.me/theorems/6e2eab7c-942a-5940-b7ee-f298642a04a7
-- title:
--   All Rows PCount: mul supp
-- statement:
--   The All Rows PCount construction uses the mul supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L522-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L522-L528

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

theorem Formalism.L2.SG.Pf.AllRowsPCount.mul_supp {H : Subgroup (∀ i, G i)} (A B : MonoidAlgebra ℂ (∀ i, G i)) (hA : ∀ γ, A.coeff γ ≠ 0 → γ ∈ H)
    (hB : ∀ γ, B.coeff γ ≠ 0 → γ ∈ H) (γ : ∀ i, G i) (h : (A * B).coeff γ ≠ 0) : γ ∈ H := by sorry
