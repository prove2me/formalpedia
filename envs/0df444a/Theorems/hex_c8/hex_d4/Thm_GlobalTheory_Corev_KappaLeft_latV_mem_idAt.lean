-- Prove2me | Theorems.hex_c8.hex_d4.Thm_GlobalTheory_Corev_KappaLeft_latV_mem_idAt
-- name    : GlobalTheory.Corev.KappaLeft.latV_mem_idAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:00:36.686359+00:00
-- url     : https://prove2.me/theorems/c8d40916-31b5-5e64-bda3-117309e3ea51
-- title:
--   Kappa Left: lat V mem id At
-- statement:
--   The Kappa Left construction uses the lat V mem id At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KappaMemLineLatticeCompletionIffScalar.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KappaMemLineLatticeCompletionIffScalar.lean#L18-L28

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_85.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAAScaledEqAtUnitSplitPlacesStatement
import Definitions.hex_40.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineMultipleMemSplitCoreLatticeCompletionIffStatement
import Definitions.hex_b9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineProjectionMemSplitCoreCompletionStatement
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesSelfDualOfSelfDualStatement
import Definitions.hex_d2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaAdjointTauFactorStatement
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MxAtEmbedKappa
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaMemLineLatticeCompletionIffScalar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Corev GlobalTheory.Corev.KappaLeft

theorem GlobalTheory.Corev.KappaLeft.latV_mem_idAt {D : D7} {S : HSp D} {L : Lat S} {P : Pl D → Prop} {y : Fin S.rank → AE D}
    (hy : y ∈ latV S L P) : ∀ r, y r ∈ idAt D P := by sorry
