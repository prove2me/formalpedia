-- Prove2me | Theorems.hex_69.hex_b0.Thm_Formalism_MainNotions_ColumnSystems_Pf_kapAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kapAt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:38.73581+00:00
-- url     : https://prove2.me/theorems/69b01751-96b0-57f1-9ee8-73c4b5c8653c
-- title:
--   Pf: kap At of
-- statement:
--   The Pf construction uses the kap At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LeadingExponentHomogeneous.lean#L186-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LeadingExponentHomogeneous.lean#L186-L228

import Definitions.hex_7b.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CharZeroOfW
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Definitions.hex_73.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolVariableLowerLetter
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_2a.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LeadingExponentHomogeneous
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.kapAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hN : KapNumAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    KapAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
