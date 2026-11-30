-- Prove2me | Theorems.hex_65.hex_99.Thm_Formalism_L2_SG_CntLocal_zhatLoc_eq
-- name    : Formalism.L2.SG.CntLocal.zhatLoc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:18:57.584283+00:00
-- url     : https://prove2.me/theorems/65992c00-6bb1-4e07-b729-34ae12f36a13
-- title:
--   Cnt Local: zhat Loc eq
-- statement:
--   The Cnt Local construction uses the zhat Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L266-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L266-L275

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

theorem Formalism.L2.SG.CntLocal.zhatLoc_eq (D : Formalism.BasicNotions.D7) {M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (L : LocSp D M) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) {T T' : D.host.E}
    (F : FlagG (VS D) D.R.rS T) (F' : FlagG (VS D) D.R.rS T') :
    ZhatLoc M δ p (Zhat F F') = (L.H p).Zhat (fun j => frFac δ p j • L.bc p (F.fvec j))
      (fun j => frFac δ p j • L.bc p (F'.fvec j)) := by sorry
