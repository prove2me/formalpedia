-- Prove2me | Theorems.hex_c2.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_symNdBL
-- name    : Formalism.MainNotions.ColumnSystems.Pf.symNdBL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:40:32.548824+00:00
-- url     : https://prove2.me/theorems/c23987b8-9c5d-5f84-9fc3-d2fb708b6924
-- title:
--   Pf: sym Nd BL
-- statement:
--   The Pf construction uses the sym Nd BL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoBlockNeZero.lean#L165-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoBlockNeZero.lean#L165-L179

import Definitions.hex_0f.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestRoom
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.symNdBL (β : GlobalTheory X) (s : Syms O C0 CE1 CE2 X) (hs : BalHom O C0 CE1 CE2 X β s) :
    IsWeightedHomogeneous (wN X) (symFam (KK O) X.p C0 CE1 CE2 X β s) (ordFam C0 CE1 CE2 X β) := by sorry
