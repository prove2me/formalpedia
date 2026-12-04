-- Prove2me | Theorems.hex_a2.hex_a3.Thm_P2M_Formalism_L2_SG_Pf_RowForm_normalFormC_of__c16a2e0b414f
-- name    : P2M_Formalism_L2_SG_Pf_RowForm_normalFormC_of__c16a2e0b414f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:21.325259+00:00
-- url     : https://prove2.me/theorems/a2a34449-8418-5724-ab7b-e01c41dde404
-- title:
--   P2 M Formalism L2 SG Pf Row Form normal Form C of  c16a2e0b414f: P2 M Formalism L2 SG Pf Row Form normal Form C of  c16a2e0b414f
-- statement:
--   The P2 M Formalism L2 SG Pf Row Form normal Form C of  c16a2e0b414f construction uses the P2 M Formalism L2 SG Pf Row Form normal Form C of  c16a2e0b414f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DecompPhaseCOf.lean#L35-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DecompPhaseCOf.lean#L35-L89

import Mathlib
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_11.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DecompPhaseCOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)

theorem P2M_Formalism_L2_SG_Pf_RowForm_normalFormC_of__c16a2e0b414f (h1 : LiftAtSomeC X Y u u' κ)
    (h2 : Formalism.L2.SG.PairVal.CellPtUnique D u u' (X.Fu u) (Y.what₂ u))
    (h3 : DecompPhaseC X Y u u' κ) (h4 : DFrameAtS X u u' i0 i0' 1) (h4' : LiftGPosC X Y u u' κ)
    (h5 : FormTranspC X Y u u' vR νq κ) :
    NormalFormC X Y u u' vR i0 i0' νq κ := by sorry

alias «Formalism».«L2».«SG».«Pf».«RowForm».«normalFormC_of'» := P2M_Formalism_L2_SG_Pf_RowForm_normalFormC_of__c16a2e0b414f
