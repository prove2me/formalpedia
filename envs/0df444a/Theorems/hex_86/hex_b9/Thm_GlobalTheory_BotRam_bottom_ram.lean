-- Prove2me | Theorems.hex_86.hex_b9.Thm_GlobalTheory_BotRam_bottom_ram
-- name    : GlobalTheory.BotRam.bottom_ram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:18:54.745246+00:00
-- url     : https://prove2.me/theorems/86b9a99f-4cdc-5c75-a17d-68b46f6d7c18
-- title:
--   Bot Ram: bottom ram
-- statement:
--   The Bot Ram construction uses the bottom ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleFinitePlacesUnramOrSplit.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleFinitePlacesUnramOrSplit.lean#L36-L59

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterUnramifiedMuStatement
import Definitions.hex_1a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridCharactersUnramifiedStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceNotNonsplitStatement
import Definitions.hex_ca.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotNonSplitStatement
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceRatioRamifiedStatement
import Definitions.hex_e4.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterQuotientNotUnramifiedAtBasePlaceIdStatement
import Definitions.hex_7d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareMuDivChiRamifiedAtTwistPlaceStatement
import Definitions.hex_9f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceNotDvdDifferentStatement
import Definitions.hex_0c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryPlaceNotDvdDifferentBaseFieldStatement
import Definitions.hex_af.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotDvdDifferentIdealStatement
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleFinitePlacesUnramOrSplit
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BotRam
open GlobalTheory.WeilParts
variable {D : D7}

theorem GlobalTheory.BotRam.bottom_ram : GBig fun {D} {T} {Lc} {sc} G _ _ _ _ => ∀ (W : G.Weil) (i j : Fin D.R.m) (A A' WW : HSp D) (X : Tri T A A' WW), IsBottomTri W i j X → ∀ (t : T) (v : HeightOneSpectrum (𝓞 D.host.F)) (e : AF D.host.F), IsPlaceIdem D v e → (GlobalTheory.WeilParts.UnramAt e (Lc.mu t (j + 1) * Lc.eta ^ (rankV D i j % 2)) ∧ GlobalTheory.WeilParts.UnramAt e (G.ch.chi (D.R.m - i) * Lc.eta ^ (rankV D i j % 2))) ∨ (¬ GlobalTheory.WeilParts.NonSplitAt D v e ∧ ¬ GlobalTheory.WeilParts.UnramAt e (Lc.mu t (j + 1) * Lc.eta ^ (rankV D i j % 2) / (G.ch.chi (D.R.m - i) * Lc.eta ^ (rankV D i j % 2))) ∧ ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F)) := by sorry
