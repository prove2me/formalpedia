-- Prove2me | Theorems.hex_84.hex_6e.Thm_Formalism_L2_SG_Pf_LocUnramP_mem_OF
-- name    : Formalism.L2.SG.Pf.LocUnramP.mem_OF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:46:00.239432+00:00
-- url     : https://prove2.me/theorems/846e50b8-f441-5856-a141-37230c784b21
-- title:
--   Loc Unram P: mem OF
-- statement:
--   The Loc Unram P construction uses the mem OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L21-L26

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

theorem Formalism.L2.SG.Pf.LocUnramP.mem_OF (x : D.host.E) (hx : D.conjF x = x) (hi : IsIntegral ℤ x) :
    ∃ y : 𝓞 D.host.F, ((y : D.host.F) : D.host.E) = x := by sorry
