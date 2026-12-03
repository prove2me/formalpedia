-- Prove2me | Theorems.hex_ad.hex_e3.Thm_Formalism_L2_SG_Pf_AtPt_snd_proj_algebraMap
-- name    : Formalism.L2.SG.Pf.AtPt.snd_proj_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:50:09.997768+00:00
-- url     : https://prove2.me/theorems/ade3da4f-c1ea-52a6-9ae3-33c5d31b78c9
-- title:
--   At Pt: snd proj algebra Map
-- statement:
--   The At Pt construction uses the snd proj algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L604-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L604-L605

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Fp K : Type} [Field Fp] [CommRing K] [Algebra Fp K] (e : K ≃ₐ[Fp] Fp × Fp)

theorem Formalism.L2.SG.Pf.AtPt.snd_proj_algebraMap (z : Fp) : p2 e (algebraMap Fp K z) = z := by sorry
