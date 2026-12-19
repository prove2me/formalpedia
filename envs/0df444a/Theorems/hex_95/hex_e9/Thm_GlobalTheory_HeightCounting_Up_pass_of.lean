-- Prove2me | Theorems.hex_95.hex_e9.Thm_GlobalTheory_HeightCounting_Up_pass_of
-- name    : GlobalTheory.HeightCounting.Up.pass_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T08:09:18.658271+00:00
-- url     : https://prove2.me/theorems/95e944d8-32c2-5f32-835c-6c3a4abdbde1
-- title:
--   Up: pass of
-- statement:
--   The Up construction uses the pass of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteLevelAndSecond.lean#L34-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteLevelAndSecond.lean#L34-L71

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_6d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondGOfHalves
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GensJAlgebraic
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_d9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstructionStartingChoicesOfFineAdelicDataStatement
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardReadingTransportAndExtensionTransStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsSymm
import Definitions.hex_49.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPosIffMemExample
import Definitions.hex_56.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RawPackEqPow
import Definitions.hex_07.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistOfSeedCharacterPowersStatement
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsAtOfPlUnder
import Definitions.hex_04.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BareStatementOfDiscreteSeriesStatement
import Definitions.hex_76.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StatementAOfPhotonCompatStatement
import Definitions.hex_5f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StatementCOfCasselmanWallachStatement
import Definitions.hex_3e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MotiveBoundOfSeriesStatement
import Definitions.hex_b1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteLevelAndSecond
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_4f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_assemble
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_68.hex_a2.Thm_GlobalTheory_DefU_ClassFin_assemble
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_ce.hex_16.Thm_GlobalTheory_Mem_Top_TwChar_subset_avoidPlaces
import Theorems.hex_5c.hex_4c.Thm_GlobalTheory_SerStd_SeriesRatS_untw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
open GlobalTheory.Mem.Top.TwChar (plUnder RootIso FrobPick avoidPlaces subset_avoidPlaces)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up

theorem GlobalTheory.HeightCounting.Up.pass_of {Q : V4.Slot} {p q r : AtP} (hp : Step KPx (fun _ _ _ _ => True) p) (hq : Step KPx (fun _ _ _ _ => True) q)
    (h : EvG fun K => ∀ B f T, K.Over B.toPre → KPx B f → T = TwDat.untw B T.pl → p K B f T →
      ∀ (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W)
        (N : NStage B C W) (G : GJStage B C) (c : V4.Core K ⟨B, C, W, V, S, N, G⟩ f T), Q K ⟨B, C, W, V, S, N, G⟩ f T c →
        ExportAt (assemble B C W V S N G) c.O.nch c.O.xd →
        ∀ (A : ℕ → Finset ℕ) (S₂ : ∀ P : Pre, Fr P → Set (HChar P.host.E) → Finset ℂ), (∀ P g Ξ, ∀ z ∈ S₂ P g Ξ, IsAlgebraic ℚ z) →
          ∃ (B' : Base) (f' : Fr B'.toPre) (T' : TwDat B'), Enl B B' ∧ HEq f' f ∧ T'.pl = T.pl ∧ T'.Avoids A ∧
            (∀ z ∈ S₂ B'.toPre f' (T'.set f'), ∃ x : B'.LL, B'.embLL x = z) ∧ KPx B' f' ∧ (q K B' f' T' → r K B' f' T')) :
    Pass KPx Q r := by sorry
