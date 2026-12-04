-- Prove2me | Theorems.hex_8a.hex_41.Thm_Formalism_L2_SG_LsDatumB_fiberCntC_of
-- name    : Formalism.L2.SG.LsDatumB.fiberCntC_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:34.165487+00:00
-- url     : https://prove2.me/theorems/8a4127a7-a6d8-5aae-9088-550bf213e3e3
-- title:
--   Ls Datum B: fiber Cnt C of
-- statement:
--   The Ls Datum B construction uses the fiber Cnt C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumBPf.lean#L83-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumBPf.lean#L83-L172

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_cf.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.LsDatumB.fiberCntC_of {L : CntLocal.LocSp D M} {nc : ℝ} (hnc : CntLocal.Formula δ L u u' F0 what₂ nc)
    {ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]} (hϖ : ∀ p, Irreducible (ϖ p)) {θ0 : ∀ p, Option ((M p).Cls D.R.rS)}
    (hL : LocOrbSum M δ u u') (hU : LocUnram M δ u u' θ0) (hR : ThRestricted M δ u u' F0 what₂ θ0)
    (hF : EligFinite u u' F0 what₂) (hQ : FiberTupleSum M δ L u u' F0 what₂) (hT : ThSome M δ u u' F0 what₂) :
    FiberCntC δ M (PairVal.vRdef D u u' F0 what₂ δ M) nc (thT M δ) (dnT M δ L ϖ) := by sorry
