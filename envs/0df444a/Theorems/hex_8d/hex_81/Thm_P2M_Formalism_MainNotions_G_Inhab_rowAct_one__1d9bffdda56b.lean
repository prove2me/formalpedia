-- Prove2me | Theorems.hex_8d.hex_81.Thm_P2M_Formalism_MainNotions_G_Inhab_rowAct_one__1d9bffdda56b
-- name    : P2M_Formalism_MainNotions_G_Inhab_rowAct_one__1d9bffdda56b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:04.424968+00:00
-- url     : https://prove2.me/theorems/8d815849-0863-56fd-9a88-b2c20c4a6e56
-- title:
--   P2 M Formalism Main Notions G Inhab row Act one  1d9bffdda56b: P2 M Formalism Main Notions G Inhab row Act one  1d9bffdda56b
-- statement:
--   The P2 M Formalism Main Notions G Inhab row Act one  1d9bffdda56b construction uses the P2 M Formalism Main Notions G Inhab row Act one  1d9bffdda56b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataRank.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataRank.lean#L71-L79

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

theorem P2M_Formalism_MainNotions_G_Inhab_rowAct_one__1d9bffdda56b (k n : ℕ) : rowAct K (n := n) (1 : Matrix (Fin k) (Fin k) K) = AlgHom.id K _ := by sorry

alias «Formalism».«MainNotions».«G».«Inhab».«rowAct_one'» := P2M_Formalism_MainNotions_G_Inhab_rowAct_one__1d9bffdda56b
