-- Prove2me | Theorems.hex_6d.hex_db.Thm_Formalism_L2_SG_Pf_LocOrbCut_isZO_eq
-- name    : Formalism.L2.SG.Pf.LocOrbCut.isZO_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:18:53.983703+00:00
-- url     : https://prove2.me/theorems/6ddbb5d6-61b8-5fa8-89cd-67fda0cdb1c2
-- title:
--   Loc Orb Cut: is ZO eq
-- statement:
--   The Loc Orb Cut construction uses the is ZO eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L113-L116

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.Pf.LocOrbCut.isZO_eq (M : Loc.Model F E) {m : ℕ} {a : Loc.Pt E (m + 1)} {O : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) E)}
    (hO : IsZO M a O) {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E} (hZ : Z ∈ O) : orbR M Z = O := by sorry
