-- Prove2me | Theorems.hex_b9.hex_b6.Thm_Formalism_MainNotions_StandardLattice_stmt_of_items
-- name    : Formalism.MainNotions.StandardLattice.stmt_of_items
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:06.737707+00:00
-- url     : https://prove2.me/theorems/b9b66fb8-7c98-5c2f-a1f9-947c108b2ca1
-- title:
--   Standard Lattice: stmt of items
-- statement:
--   The Standard Lattice construction uses the stmt of items property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L590-L600
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L590-L600

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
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
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal

theorem Formalism.MainNotions.StandardLattice.stmt_of_items (D : D7) (Lv : LevelData D) (sc : Scale) (C3 C0 C : ℝ)
    (h1 : IntegralityFromMetric D) (h2a : AbsoluteConstantSecondPart D) (h2 : HodgeTateFromSandwich D) (h3a : TheoremThreeCompactDual D C3) (h3 : TowerRallisLemma D C3)
    (h4 : ThetaChernBoundOfLastLine D Lv C3) (h4B : PartFourSectionBStatement D Lv sc C3 C0) (h5 : GGFromIrreducibility D sc C3 C0 C) :
    Stmt D Lv sc C3 C0 C := by sorry
