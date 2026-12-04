-- Prove2me | Theorems.hex_c9.hex_71.Thm_Formalism_L2_SG_Pf_LocCP_agree_mk
-- name    : Formalism.L2.SG.Pf.LocCP.agree_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:29.852368+00:00
-- url     : https://prove2.me/theorems/c97120db-95b8-5c74-8d8e-ab7f75e22b90
-- title:
--   Loc CP: agree mk
-- statement:
--   The Loc CP construction uses the agree mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L478-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L478-L493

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

theorem Formalism.L2.SG.Pf.LocCP.agree_mk (δf : ∀ q : PlF D, (D.s.atP q).Fp) (hcf : ∀ q : PlF D, Continuous (D.s.atP q).psiE)
    (hdf : ∀ q : PlF D, DualAt q (δf q)) (huf : ∀ q : PlF D, UnramAt q) (μf : ∀ q : PlF D, Measure (D.s.atP q).Ep)
    (p : PlF D) (hμ : (μf p).IsAddHaarMeasure) (hσ : SigmaFinite (μf p)) (h1 : μf p (RR p) = 1) (hδ : δf p ≠ 0) :
    Agree δf (fun q => mkModel q (δf q) (hcf q) (hdf q) (huf q) (μf q)) p := by sorry
