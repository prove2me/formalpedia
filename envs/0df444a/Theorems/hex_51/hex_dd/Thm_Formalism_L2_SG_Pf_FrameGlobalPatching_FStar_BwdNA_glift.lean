-- Prove2me | Theorems.hex_51.hex_dd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_glift
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.glift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:30.521339+00:00
-- url     : https://prove2.me/theorems/51ddfb7e-defd-52df-8f9b-3008ce529e21
-- title:
--   Bwd NA: glift
-- statement:
--   The Bwd NA construction uses the glift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNA.lean#L99-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNA.lean#L99-L138

import Mathlib
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_f1.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S}
variable (S)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.glift (P Q : Submodule (𝓞 E) S.V) (hP : P.FG) (Y Z : Submodule E S.V)
    (hPZ : ∀ x ∈ P, x ∈ Z → x ∈ Q) (hs : ∀ x ∈ P, ∃ y ∈ Q, y - x ∈ Y) :
    ∃ δ : P →ₗ[𝓞 E] S.V, (∀ x, δ x ∈ Y) ∧ (∀ x : P, (x : S.V) ∈ Z → δ x = 0) ∧
      (∀ x : P, (x : S.V) + δ x ∈ Q) := by sorry
