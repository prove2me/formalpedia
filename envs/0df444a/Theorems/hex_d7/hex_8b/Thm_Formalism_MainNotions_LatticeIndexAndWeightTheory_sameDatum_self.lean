-- Prove2me | Theorems.hex_d7.hex_8b.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_sameDatum_self
-- name    : Formalism.MainNotions.LatticeIndexAndWeightTheory.sameDatum_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:19.968273+00:00
-- url     : https://prove2.me/theorems/d78b4147-a72d-5479-b15b-a428f8e07eee
-- title:
--   Lattice Index And Weight Theory: same Datum self
-- statement:
--   The Lattice Index And Weight Theory construction uses the same Datum self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeIndexAndWeightTheory.lean#L142-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeIndexAndWeightTheory.lean#L142-L156

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeIndexAndWeightTheory
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D) {u u' : D.what₂.Word}

theorem Formalism.MainNotions.LatticeIndexAndWeightTheory.sameDatum_self {D : D7} {X : TermTie D} {u : D.what₂.Word} (hN : NormOK X u) {t : D.s.Term u u} (ht : IsInertiaCyclotomicGeneratorElement t) :
    SameDatum X t t := by sorry
