-- Prove2me | Theorems.hex_4b.hex_af.Thm_Formalism_L2_SG_Pf_LocUnramP_exists_theta
-- name    : Formalism.L2.SG.Pf.LocUnramP.exists_theta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:22:28.62602+00:00
-- url     : https://prove2.me/theorems/4bafb525-b37f-5966-afad-8636368d9318
-- title:
--   Loc Unram P: exists theta
-- statement:
--   The Loc Unram P construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L28-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L28-L66

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)

theorem Formalism.L2.SG.Pf.LocUnramP.exists_theta : ∃ (θ : D.host.E) (c tr nm : 𝓞 D.host.F), IsIntegral ℤ θ ∧
    ((c : D.host.F) : D.host.E) = (θ - D.conjF θ) ^ 2 ∧ c ∉ p.asIdeal ∧
    ((tr : D.host.F) : D.host.E) = θ + D.conjF θ ∧ ((nm : D.host.F) : D.host.E) = θ * D.conjF θ := by sorry
