-- Prove2me | Theorems.hex_bd.hex_e9.Thm_GlobalTheory_RunIn_Check_gamAt_iff
-- name    : GlobalTheory.RunIn.Check.gamAt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:04.712374+00:00
-- url     : https://prove2.me/theorems/bde9782f-90d2-5814-ac7f-825643d45ba9
-- title:
--   Check: gam At iff
-- statement:
--   The Check construction uses the gam At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L65-L67

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.RunIn.Check.gamAt_iff (T : Core D) : GamAt T ↔ ∀ j, InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ →
    GlobalTheory.FrameNorm.HasPrinc (⟨(T.U j σ).Comp, (T.U j σ).X, (T.U j σ).un⟩ : Formalism.L2.PjFree.Unf _ _ σ _) T.Q.l.M := by sorry
