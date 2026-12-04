-- Prove2me | Theorems.hex_d0.hex_53.Thm_P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868
-- name    : P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:04:37.908591+00:00
-- url     : https://prove2.me/theorems/d05346ff-6732-59a1-a3da-770af3ade401
-- title:
--   P2 M Formalism L2 SG Pf All Rows PCount mul coeff compl  ba738ba9c868: P2 M Formalism L2 SG Pf All Rows PCount mul coeff compl  ba738ba9c868
-- statement:
--   The P2 M Formalism L2 SG Pf All Rows PCount mul coeff compl  ba738ba9c868 construction uses the P2 M Formalism L2 SG Pf All Rows PCount mul coeff compl  ba738ba9c868 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L497-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L497-L520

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

theorem P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868 {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ i, q i ↔ ¬ p i)
    (A B : MonoidAlgebra ℂ (∀ i, G i)) (hA : ∀ γ, A.coeff γ ≠ 0 → γ ∈ Sub p)
    (hB : ∀ γ, B.coeff γ ≠ 0 → γ ∈ Sub q) (γ : ∀ i, G i) :
    (A * B).coeff γ = A.coeff (proj p γ) * B.coeff (proj q γ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«AllRowsPCount».«mul_coeff_compl'» := P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868
