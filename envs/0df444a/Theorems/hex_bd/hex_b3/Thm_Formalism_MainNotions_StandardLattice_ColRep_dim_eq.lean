-- Prove2me | Theorems.hex_bd.hex_b3.Thm_Formalism_MainNotions_StandardLattice_ColRep_dim_eq
-- name    : Formalism.MainNotions.StandardLattice.ColRep.dim_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:50:44.364967+00:00
-- url     : https://prove2.me/theorems/bdb38fa2-413a-554d-ae70-c40eabd3e6f1
-- title:
--   Col Rep: dim eq
-- statement:
--   The Col Rep construction uses the dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L83-L92

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
open scoped TensorProduct
attribute [instance] ColRep.nacg ColRep.ips

theorem Formalism.MainNotions.StandardLattice.ColRep.dim_eq {D : D7} {Lv : LevelData D} {u : D.what₂.Word} (X : ColRep D Lv u) (hW : AdmittedWeylDimension D) :
    ((Module.finrank ℂ X.V : ℕ) : ℝ) = ∏ ρ, dimV (uColR D u ρ) := by sorry
