-- Prove2me | Theorems.hex_77.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zbi
-- name    : Formalism.FourierDecayAlt.P.Mx2.zf_zbi
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:05:35.866707+00:00
-- url     : https://prove2.me/theorems/77df3027-4b90-4384-bee5-ad398c3b5f1b
-- title:
--   Mx2: zf zbi
-- statement:
--   The Mx2 construction uses the zf zbi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L274-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L274-L274

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Mx2.zf_zbi : ZF ((coord vzb)⁻¹ : Fn r) := by sorry
