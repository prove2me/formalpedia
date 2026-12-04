-- Prove2me | Theorems.hex_69.hex_a4.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_isotropicSpan_orthogonal_anisotropicVector
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf.isotropicSpan_orthogonal_anisotropicVector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:59.648408+00:00
-- url     : https://prove2.me/theorems/69a474d0-3b80-5a2e-ae57-17df3071eda9
-- title:
--   Span Om Pf: isotropic Span orthogonal anisotropic Vector
-- statement:
--   The Span Om Pf construction uses the isotropic Span orthogonal anisotropic Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsotropicSpanOrthogonalAnisotropicVector.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsotropicSpanOrthogonalAnisotropicVector.lean#L45-L48

import Mathlib
import Definitions.hex_4e.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaID
import Definitions.hex_ee.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
import Definitions.hex_f1.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNA
import Definitions.hex_81.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsotropicSpanOrthogonalAnisotropicVector
import Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf.isotropicSpan_orthogonal_anisotropicVector {T : D.host.E} (F : FlagG (VS D) D.R.rS T) {x : (VS D).V} (hx : x ∈ F.X) :
    (VS D).hT x F.z = 0 := by sorry
