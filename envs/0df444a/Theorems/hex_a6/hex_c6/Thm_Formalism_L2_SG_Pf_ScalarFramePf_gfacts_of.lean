-- Prove2me | Theorems.hex_a6.hex_c6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_gfacts_of
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.gfacts_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:01:40.988935+00:00
-- url     : https://prove2.me/theorems/a6c6b11c-baae-5a84-b363-edcc310c83f3
-- title:
--   Scalar Frame Pf: gfacts of
-- statement:
--   The Scalar Frame Pf construction uses the gfacts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfL.lean#L44-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfL.lean#L44-L271

import Mathlib
import Definitions.hex_ee.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
import Definitions.hex_9b.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfL
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_74.hex_8b.Thm_PI_ScalarPairDr_W_finrank_orth
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_b8.hex_59.Thm_PI_ScalarPairDr_W_mem_ThPairs
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_bf.hex_c0.Thm_PI_ScalarPairDr_W_mem_orth_span
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open PI.ScalarPairDr.W (mem_orth hT_swap orth_orth finrank_orth fvec_castSucc fvec_last mem_orth_span
  mem_ThPairs)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}

theorem Formalism.L2.SG.Pf.ScalarFramePf.gfacts_of (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T')
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hF : FixedHyp D Λ F) (hl' : IsLift Λ F') (hl'' : IsLift Λ F'') (hc' : IsFixedConv Λ (gS D) F')
    (hc'' : IsFixedConv Λ (gS D) F'') (hP : IsPair Λ F F' F'' β (gS D))
    (hs : Lat.s0 Λ F F' F'' β D.R.k = 1) (hsc : IsScalar Λ F F' F'' β)
    (hG' : Gval F F' ≠ 0) (hG'' : Gval F F'' ≠ 0) (hT0 : T ≠ 0) (hT0' : T' ≠ 0) :
    GFacts Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β := by sorry
