-- Prove2me | Theorems.hex_67.hex_5f.Thm_GlobalTheory_KapStep_colExt
-- name    : GlobalTheory.KapStep.colExt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:58:55.818635+00:00
-- url     : https://prove2.me/theorems/675f3866-b76d-51fb-b598-20bed8f68e30
-- title:
--   Kap Step: col Ext
-- statement:
--   The Kap Step construction uses the col Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticePairCharacterIndicatorTransformEqCosetInd.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticePairCharacterIndicatorTransformEqCosetInd.lean#L17-L30

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_51.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineModelKappaTransformIsLocalModel
import Definitions.hex_1d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingDualIndicatorAddNonzeroCosets
import Definitions.hex_b9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhat
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatTensorIndicatorCharacterFacts
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceModelExtensionLineLatticeStatement
import Definitions.hex_43.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SbHalfOfNsmul
import Definitions.hex_8e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticePairCharacterIndicatorTransformEqCosetInd
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)
noncomputable section
open GlobalTheory GlobalTheory.KapStep
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KapStep.colExt : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (L T : HSp D) (n : Type) [Fintype n] [DecidableEq n] (β : Frame p T n) (ζ : Fin L.rank → D.host.E) (s : k), s ≠ 0 → ∀ (FL : GlobalTheory.LocMod.Frame k L.rank Unit), (∀ r, FL.β r () = s * (GlobalTheory.LocMod.Place.ofSplitPt p).pr (ζ r)) → ∀ (a : (n → k) → ℂ) (c : SB (Matrix n Unit k)), (∀ M, c.1 M = a (s⁻¹ • fun r => M r ())) → GlobalTheory.LocMod.Witness.ext (GlobalTheory.LocMod.Place.ofSplitPt p) FL (GlobalTheory.LocMod.Frame.ofFinPl β) c = colFun β ζ a := by sorry
