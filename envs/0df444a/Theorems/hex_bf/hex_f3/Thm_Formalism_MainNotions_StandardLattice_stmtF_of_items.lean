-- Prove2me | Theorems.hex_bf.hex_f3.Thm_Formalism_MainNotions_StandardLattice_stmtF_of_items
-- name    : Formalism.MainNotions.StandardLattice.stmtF_of_items
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:06.545133+00:00
-- url     : https://prove2.me/theorems/bff303a1-8315-5ed1-bec7-15bedc2d2217
-- title:
--   Standard Lattice: stmt F of items
-- statement:
--   The Standard Lattice construction uses the stmt F of items property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L639-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L639-L648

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.StandardLattice.stmtF_of_items (C3 : ℝ) (h1 : PeriodFamilyStatement Fm) (h2a : FamilyMassTheoremAll Fm) (h2 : DeterminantValueFamily Fm)
    (h3a : FamilyTheoremThreeAll Fm C3) (h3 : FlatLineDegreeFamilyStatement Fm C3) (h4 : LiftNormFamilyStatement Fm C3) (h4B : FamilySectionBStatement Fm C3)
    (h5 : DegreeBoundFamilyStatement Fm C3) : KudlaFamilyStatement Fm C3 := by sorry
