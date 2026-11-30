-- Prove2me | Theorems.hex_a2.hex_70.Thm_Formalism_MainNotions_JumpSetsAlt_stmtF_of_all
-- name    : Formalism.MainNotions.JumpSetsAlt.stmtF_of_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:02:51.438137+00:00
-- url     : https://prove2.me/theorems/a270debc-545b-5846-ae59-9f44aa99a2d5
-- title:
--   Jump Sets Alt: stmt F of all
-- statement:
--   The Jump Sets Alt construction uses the stmt F of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L802-L815
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L802-L815

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}

theorem Formalism.MainNotions.JumpSetsAlt.stmtF_of_all {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
    (h : ∀ A0 : ℝ, ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      Stmt (Fm.D x i) (Fm.L x i) (XF x hx i) A0 30 2)
    (h0 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i) →
      ConclusionW (Fm.D x i) (XF x hx i) ∧ Conclusion1 (Fm.D x i) (Fm.L x i) (XF x hx i) ∧ Conclusion2 (Fm.D x i) (XF x hx i)) :
    KudlaFamilyStatement Fm XF := by sorry
