-- Prove2me | Theorems.hex_5a.hex_d0.Thm_P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d
-- name    : P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:13:21.161417+00:00
-- url     : https://prove2.me/theorems/5ad086ac-8979-404c-b7b1-4d612ee6015c
-- title:
--   P2 M Formalism L2 SG Cnt Local h smul right  93c7534efb6d: P2 M Formalism L2 SG Cnt Local h smul right  93c7534efb6d
-- statement:
--   The P2 M Formalism L2 SG Cnt Local h smul right  93c7534efb6d construction uses the P2 M Formalism L2 SG Cnt Local h smul right  93c7534efb6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/CntLocal.lean#L155-L158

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
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] [MeasurableSpace E] {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
    (H : Formalism.MainNotions.S.Loc.HermSp M V)

theorem P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d (c : E) (x y : V) : H.h x (c • y) = M.L.cj c * H.h x y := by sorry

alias «Formalism».«L2».«SG».«CntLocal».«h_smul_right'» := P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d
