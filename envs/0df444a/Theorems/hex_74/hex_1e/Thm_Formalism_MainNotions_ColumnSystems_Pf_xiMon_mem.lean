-- Prove2me | Theorems.hex_74.hex_1e.Thm_Formalism_MainNotions_ColumnSystems_Pf_xiMon_mem
-- name    : Formalism.MainNotions.ColumnSystems.Pf.xiMon_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:07.546893+00:00
-- url     : https://prove2.me/theorems/741eec4b-418e-54fe-af58-1d5687d9369c
-- title:
--   Pf: xi Mon mem
-- statement:
--   The Pf construction uses the xi Mon mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockRank.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockRank.lean#L136-L154

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)

theorem Formalism.MainNotions.ColumnSystems.Pf.xiMon_mem (b : ℕ) (β : Fin r → ℕ) (hβ : ∑ c, β c = b) : xiMon (KK O) N r D.T.t β ∈ XiPolZ O N r D.T.t b := by sorry
