-- Prove2me | Theorems.hex_62.hex_6b.Thm_LateralTheory_EtaleTrace_LFinCut_normal_of_smooth
-- name    : LateralTheory.EtaleTrace.LFinCut.normal_of_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T01:13:57.264375+00:00
-- url     : https://prove2.me/theorems/626b2f3b-1f2d-59c6-86d5-7743a375f386
-- title:
--   LFin Cut: normal of smooth
-- statement:
--   The LFin Cut construction uses the normal of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LFinCut.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LFinCut.lean#L12-L19

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_28.hex_29.Def_Development_EtaleCohomology_EtaleTrace_LFinCut
import Theorems.hex_01.hex_43.Thm_P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LFinCut

theorem LateralTheory.EtaleTrace.LFinCut.normal_of_smooth {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ S k) [Smooth p] : GlobalTheory.IsNormalScheme X := by sorry
