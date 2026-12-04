-- Prove2me | Theorems.hex_a2.hex_96.Thm_Formalism_L2_SG_PairVal_Kgs_fin
-- name    : Formalism.L2.SG.PairVal.Kgs_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:42:30.614801+00:00
-- url     : https://prove2.me/theorems/a296cbd0-1b5b-518e-b6f7-3c934fc1682c
-- title:
--   Pair Val: Kgs fin
-- statement:
--   The Pair Val construction uses the Kgs fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/PairVal.lean#L348-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/PairVal.lean#L348-L352

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PairVal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (Q : PairSys D u u' F0 what₂)

theorem Formalism.L2.SG.PairVal.Kgs_fin (vR : Term D u u' F0 what₂ → ℝ) (hF : KgsFinite Q) (w w' : Point D.host.E (D.R.rS + 1)) :
    KgsOf vR Q w w' = ∑ p ∈ (hF w w').toFinset,
      (massTerm (Q.fst p) : ℂ) * cAt vR (Q.fst p) w * star (cAt vR (Q.snd p) w') := by sorry
