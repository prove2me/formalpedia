-- Prove2me | Theorems.hex_70.hex_f8.Thm_Formalism_L2_SG_CntLocal_nu_eq_zero_of_GZ
-- name    : Formalism.L2.SG.CntLocal.nu_eq_zero_of_GZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:41:47.178226+00:00
-- url     : https://prove2.me/theorems/70f8afc1-471c-5ef1-9ce2-82ad68af2ceb
-- title:
--   Cnt Local: nu eq zero of GZ
-- statement:
--   The Cnt Local construction uses the nu eq zero of GZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L277-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L277-L290

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.CntLocal
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
open scoped BigOperators
open Classical ValuativeRel
set_option linter.dupNamespace false
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
attribute [instance] LocSp.acg LocSp.mod
variable {D}
variable {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem Formalism.L2.SG.CntLocal.nu_eq_zero_of_GZ (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (Z : MatZ D) (hZ : GZ T T' Z = 0) :
    Formalism.L2.SG.CntLocal.nu T' F0 what₂ Z = 0 := by sorry
