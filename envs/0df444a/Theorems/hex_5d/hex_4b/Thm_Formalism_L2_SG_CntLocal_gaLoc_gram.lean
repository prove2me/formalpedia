-- Prove2me | Theorems.hex_5d.hex_4b.Thm_Formalism_L2_SG_CntLocal_gaLoc_gram
-- name    : Formalism.L2.SG.CntLocal.gaLoc_gram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:07.444912+00:00
-- url     : https://prove2.me/theorems/5d4bb9f4-480f-5564-9b5f-8429c0a84b52
-- title:
--   Cnt Local: ga Loc gram
-- statement:
--   The Cnt Local construction uses the ga Loc gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L211-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L211-L219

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

theorem Formalism.L2.SG.CntLocal.gaLoc_gram (D : Formalism.BasicNotions.D7) {M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (L : LocSp D M) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) {T T' : D.host.E}
    (F : FlagG (VS D) D.R.rS T) (F' : FlagG (VS D) D.R.rS T') (a b : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) :
    GaLoc M δ p T T' (Zhat F F') a b =
      (L.H p).h (phi δ p b • L.bc p (Sum.elim F.fvec F'.fvec b)) (phi δ p a • L.bc p (Sum.elim F.fvec F'.fvec a)) := by sorry
