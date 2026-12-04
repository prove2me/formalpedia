-- Prove2me | Theorems.hex_99.hex_88.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_ld_map
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.ld_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:23:46.504411+00:00
-- url     : https://prove2.me/theorems/99889dbe-6a67-5f05-b219-9e4cb0f8e4e9
-- title:
--   Split Coefficient Components: ld map
-- statement:
--   The Split Coefficient Components construction uses the ld map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CrossTranspose.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CrossTranspose.lean#L60-L63

import Mathlib
import Definitions.hex_46.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerShOfKind
import Definitions.hex_08.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossTranspose
import Theorems.hex_ca.hex_54.Thm_Formalism_MainNotions_Gaps_LevGap_ld_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {K K' : Type*} [CommRing K] [CommRing K'] {r : ℕ}

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.ld_map (f : K →+* K') (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) : ld (A.map f) = f (ld A) := by sorry
