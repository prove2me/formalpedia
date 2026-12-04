-- Prove2me | Theorems.hex_88.hex_da.Thm_Formalism_L2_SG_Pf_LocCP_locBody_of
-- name    : Formalism.L2.SG.Pf.LocCP.locBody_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:30.823039+00:00
-- url     : https://prove2.me/theorems/88daec13-8f1d-56bd-812f-5e1ac6389ba4
-- title:
--   Loc CP: loc Body of
-- statement:
--   The Loc CP construction uses the loc Body of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L495-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L495-L501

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

theorem Formalism.L2.SG.Pf.LocCP.locBody_of (D : D7) (hT : LocTied D) (h1 : LocDualC) (h2 : LocUnramC) (h3 : LocPsiContC) (h4 : LocHaarC) :
    ∃ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
      (∀ p, Agree δ M p) ∧ ∀ p, PinAt p (δ p) := by sorry
