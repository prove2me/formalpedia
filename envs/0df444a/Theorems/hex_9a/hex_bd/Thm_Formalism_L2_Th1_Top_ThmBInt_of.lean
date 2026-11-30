-- Prove2me | Theorems.hex_9a.hex_bd.Thm_Formalism_L2_Th1_Top_ThmBInt_of
-- name    : Formalism.L2.Th1.Top.ThmBInt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:02:45.161367+00:00
-- url     : https://prove2.me/theorems/9abd17f2-84f7-4964-a83d-7bc2d970a3da
-- title:
--   Top: Thm BInt of
-- statement:
--   The Top construction uses the Thm BInt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThmBGaussIntOf.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThmBGaussIntOf.lean#L11-L19

import Definitions.hex_f6.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementD
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_93.hex_73.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussIntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open CAux

theorem Formalism.L2.Th1.Top.ThmBInt_of (hC : CalcP) (hS : ShapeCM) : ThmBInt := by sorry
