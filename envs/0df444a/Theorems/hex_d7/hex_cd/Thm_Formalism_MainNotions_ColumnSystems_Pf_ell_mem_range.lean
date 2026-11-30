-- Prove2me | Theorems.hex_d7.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ell_mem_range
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ell_mem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:15.77118+00:00
-- url     : https://prove2.me/theorems/d7cd8ba7-5f65-54c8-881d-8e488eb14ca6
-- title:
--   Pf: ell mem range
-- statement:
--   The Pf construction uses the ell mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockRank.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockRank.lean#L93-L101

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ell_mem_range (i : ↥(IF (r := r) D)) (y : MvPolynomial (Fin N × Fin r) (KK O)) (hy : y ∈ Yx (O := O) D i.1) :
    ell D i.1.1 i.1.2 y ∈ LinearMap.range (Ltot (O := O) D) := by sorry
