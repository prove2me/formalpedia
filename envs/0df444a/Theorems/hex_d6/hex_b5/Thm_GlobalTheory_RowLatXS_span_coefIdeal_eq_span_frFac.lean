-- Prove2me | Theorems.hex_d6.hex_b5.Thm_GlobalTheory_RowLatXS_span_coefIdeal_eq_span_frFac
-- name    : GlobalTheory.RowLatXS.span_coefIdeal_eq_span_frFac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:24:58.196566+00:00
-- url     : https://prove2.me/theorems/d6b50b5f-474f-5353-bd53-9b93a5f9ff3c
-- title:
--   Row Lat XS: span coef Ideal eq span fr Fac
-- statement:
--   The Row Lat XS construction uses the span coef Ideal eq span fr Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanCoefficientIdealEqSpanFrameScale.lean#L41-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanCoefficientIdealEqSpanFrameScale.lean#L41-L130

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFlagScaledFrameEqBaseChangeFlagStatement
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledLocalDualCoeffEqGlobalCoeffStatement
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStepLocallyStandardDualCoeffIntegralStatement
import Definitions.hex_85.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFlagStepLocallyStandardDualCoeffOneStatement
import Definitions.hex_ec.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanCoefficientIdealEqSpanFrameScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLatXS
set_option maxHeartbeats 1000000

theorem GlobalTheory.RowLatXS.span_coefIdeal_eq_span_frFac : ∀ (D : D7) (T : D.host.E) (G : LFlag (VS D) D.R.rS T) (Z : LocDat D) (A : ∀ p : PlF D, LocNG.FrameD (locH Z p) D.R.rS), (∀ p, (A p).f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ n ∈ (A p).N, ∃ L, (A p).IsInner L ∧ lattice₂ D Z.M p Λ = LocNG.img n ((A p).LamStd L)) → ∀ (p : PlF D) (a : Fin D.R.rS), Submodule.span (Z.M p).L.O ((D.s.atP p).ιE '' (GlobalTheory.RowLatXS.Ia Λ G.fl a : Set D.host.E)) = Submodule.span (Z.M p).L.O {frFac Z.δ p a.castSucc} := by sorry
