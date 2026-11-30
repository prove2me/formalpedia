-- Prove2me | Theorems.hex_79.hex_18.Thm_Formalism_L2_SG_CntLocal_gaPlus_gram_G
-- name    : Formalism.L2.SG.CntLocal.gaPlus_gram_G
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:38.654129+00:00
-- url     : https://prove2.me/theorems/79188b90-441d-5c61-8639-38702e9ce4a3
-- title:
--   Cnt Local: ga Plus gram G
-- statement:
--   The Cnt Local construction uses the ga Plus gram G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L221-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L221-L246

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.SG.CntLocal.gaPlus_gram_G (D : Formalism.BasicNotions.D7) {M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (L : LocSp D M) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) {T T' : D.host.E}
    (F : FlagG (VS D) D.R.rS T) (F' : FlagG (VS D) D.R.rS T') (g : Formalism.MainNotions.S.Loc.SplitG (M p).L)
    (hg : (M p).split = some g) (a b : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) :
    let x : Fin (D.R.rS + 1) → L.V p := fun j => frFac δ p j • L.bc p (F.fvec j)
    let x' : Fin (D.R.rS + 1) → L.V p := fun j => frFac δ p j • L.bc p (F'.fvec j)
    let mm := Sum.elim x (fun j => algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) • (x' j - x j))
    GaPlus M δ p T T' (Zhat F F') a b = (L.H p).h (mm b) (mm a) := by sorry
