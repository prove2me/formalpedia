-- Prove2me | Theorems.hex_49.hex_9c.Thm_Formalism_L2_SG_Pf_LocCP_mkModel_R
-- name    : Formalism.L2.SG.Pf.LocCP.mkModel_R
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:54.382155+00:00
-- url     : https://prove2.me/theorems/499c6330-a371-54f2-9090-b014349f03e3
-- title:
--   Loc CP: mk Model R
-- statement:
--   The Loc CP construction uses the mk Model R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L470-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L470-L476

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory
attribute [local instance] factRes
variable {D : D7}

theorem Formalism.L2.SG.Pf.LocCP.mkModel_R (p : PlF D) (δ : (D.s.atP p).Fp) (hc : Continuous (D.s.atP p).psiE) (hd : DualAt p δ)
    (hu : UnramAt p) (μ : Measure (D.s.atP p).Ep) :
    ((mkModel p δ hc hd hu μ).R : Set (D.s.atP p).Ep) = RR p := by sorry
