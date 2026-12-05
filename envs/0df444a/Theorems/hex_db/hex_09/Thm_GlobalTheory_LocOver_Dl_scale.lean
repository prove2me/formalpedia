-- Prove2me | Theorems.hex_db.hex_09.Thm_GlobalTheory_LocOver_Dl_scale
-- name    : GlobalTheory.LocOver.Dl_scale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:03.867099+00:00
-- url     : https://prove2.me/theorems/db09f305-07ce-5d00-a6e9-059bc3584317
-- title:
--   Loc Over: Dl scale
-- statement:
--   The Loc Over construction uses the Dl scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnsignedLocalTermRowLatticeIsTerm.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnsignedLocalTermRowLatticeIsTerm.lean#L31-L46

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
  Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical
open GlobalTheory GlobalTheory.LocOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem GlobalTheory.LocOver.Dl_scale (H : HermSp M V) {r : ℕ} (s s' : Fin (r + 1) → E) (f f' : Fin (r + 1) → V) (l : ℕ)
    (hl : l ≤ r + 1) :
    H.Dl (fun a => s a • f a) (fun b => s' b • f' b) l =
      (∏ i : Fin l, M.L.cj (s (Fin.castLE hl i)) * s' (Fin.castLE hl i)) * H.Dl f f' l := by sorry
