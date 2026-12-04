-- Prove2me | Theorems.hex_70.hex_03.Thm_Formalism_MainNotions_Ext_Lw_rankTiesF_of_col
-- name    : Formalism.MainNotions.Ext.Lw.rankTiesF_of_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:14.662095+00:00
-- url     : https://prove2.me/theorems/7003e196-eb3c-53cb-b8ee-fdb9cdbfdb5d
-- title:
--   Lw: rank Ties F of col
-- statement:
--   The Lw construction uses the rank Ties F of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/LwRankTies.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/LwRankTies.lean#L29-L44

import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2c.hex_48.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLz
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.Ext.Lw.rankTiesF_of_col {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      StandardLattice.adm17 (Fm.D x i) (Fm.ex x hx i).lev ∧ StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev ∧ StandardLattice.AdmittedWeylDimension (Fm.D x i) ∧
        ∀ u : (Fm.D x i).what₂.Word, ∃ X : StandardLattice.ColRep (Fm.D x i) (Fm.ex x hx i).lev u,
          StandardLattice.BaseWeightColumnCondition (Fm.D x i) (Fm.ex x hx i).lev u X) :
    RankTiesF Fm := by sorry
