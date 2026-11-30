-- Prove2me | Theorems.hex_4b.hex_0e.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockFormAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.blockFormAt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:44.208262+00:00
-- url     : https://prove2.me/theorems/4b0ea501-37d5-5821-96b4-6396e2555ea0
-- title:
--   Pf: block Form At of
-- statement:
--   The Pf construction uses the block Form At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L215-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L215-L333

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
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

theorem Formalism.MainNotions.ColumnSystems.Pf.blockFormAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc H : ℝ} (hCm : 17 ≤ Cm)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hIo : IoFockAt) (hEig : EigAt) (hHom : HomAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hDvd : DvdAt) (hSat : SatAt)
    (hG : GThetaAt) (hF : FactAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    BlockFormAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by sorry
