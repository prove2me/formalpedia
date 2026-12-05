-- Prove2me | Theorems.hex_75.hex_c2.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_GaPlusTh_holds
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.GaPlusTh_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:54:32.888479+00:00
-- url     : https://prove2.me/theorems/75c228a9-0d55-571c-b65a-a5c0c84d0049
-- title:
--   Split Coefficient Components: Ga Plus Th holds
-- statement:
--   The Split Coefficient Components construction uses the Ga Plus Th holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GaPlusThHolds.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GaPlusThHolds.lean#L12-L14

import Mathlib
import Definitions.hex_0c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossOfComp
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Definitions.hex_54.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GaPlusThHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
open Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.GaPlusTh_holds {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) : GaPlusTh M δ u u' := by sorry
