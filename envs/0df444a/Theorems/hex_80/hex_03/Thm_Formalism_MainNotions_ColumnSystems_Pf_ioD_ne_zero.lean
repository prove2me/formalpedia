-- Prove2me | Theorems.hex_80.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_ne_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioD_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:40:36.110418+00:00
-- url     : https://prove2.me/theorems/8003ce14-b414-5a42-b560-286d90252918
-- title:
--   Pf: io D ne zero
-- statement:
--   The Pf construction uses the io D ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoBlockNeZero.lean#L200-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoBlockNeZero.lean#L200-L206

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ioD_ne_zero (hp : 0 < X.p) {mu : ℝ} (β : GlobalTheory X) (j : Fin (numSeg X.TT))
    {u : MvPolynomial (BVar (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t) (KK O)} (hu : u ≠ 0) :
    ioD O C0 CE1 CE2 mu X β j u ≠ 0 := by sorry
