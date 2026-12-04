-- Prove2me | Theorems.hex_b2.hex_e8.Thm_Formalism_L2_SG_FamDefs_orbitFamilyIdentity_at_volume
-- name    : Formalism.L2.SG.FamDefs.orbitFamilyIdentity_at_volume
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:04:55.412843+00:00
-- url     : https://prove2.me/theorems/b2e80fde-e2b0-53e7-ad20-83592eba2b75
-- title:
--   Fam Defs: orbit Family Identity at volume
-- statement:
--   The Fam Defs construction uses the orbit Family Identity at volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L132-L138

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
variable {Y u u'}

theorem Formalism.L2.SG.FamDefs.orbitFamilyIdentity_at_volume {Cl Nu : Type} {TS : Set (TauC Y u u')} {cls : TauC Y u u' → Cl} {nml : TauC Y u u' → Nu}
    {γ : PN.Pts D.host.E D.R.rS} {Fm : LocFam (zOf Y) Cl Nu} (hT : FamTie TS cls nml γ Fm)
    (h : ∃ v, OrbitFamilyIdentityAt Fm v) : OrbitFamilyIdentityAt Fm Fm.V0 := by sorry
