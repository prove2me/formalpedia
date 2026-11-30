-- Prove2me | Theorems.hex_97.hex_f6.Thm_Formalism_MainNotions_Gaps_MI_stdForm_isSymm
-- name    : Formalism.MainNotions.Gaps.MI.stdForm_isSymm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:13:21.266056+00:00
-- url     : https://prove2.me/theorems/97f69ab2-7a0f-5d26-b751-4b0c698dc3bf
-- title:
--   MI: std Form is Symm
-- statement:
--   The MI construction uses the std Form is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L20-L27

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem Formalism.MainNotions.Gaps.MI.stdForm_isSymm (n : ℕ) : (stdForm K n).IsSymm := by sorry
