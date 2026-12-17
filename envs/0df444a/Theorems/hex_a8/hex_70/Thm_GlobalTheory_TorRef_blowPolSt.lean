-- Prove2me | Theorems.hex_a8.hex_70.Thm_GlobalTheory_TorRef_blowPolSt
-- name    : GlobalTheory.TorRef.blowPolSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:48:08.742842+00:00
-- url     : https://prove2.me/theorems/a870bc5f-e669-59c2-bb8a-36db3219ec2f
-- title:
--   Tor Ref: blow Pol St
-- statement:
--   The Tor Ref construction uses the blow Pol St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupPolarizationHolds.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupPolarizationHolds.lean#L21-L50

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_4c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySabMapOfCompatibleStatement
import Definitions.hex_66.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullbackStatement
import Definitions.hex_be.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMapStatement
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorAddStatement
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorNsmulStatement
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmIsLBOfAmpleStatement
import Definitions.hex_fb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmPullbackIsoStatement
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupTwistedBundleIsoStatement
import Definitions.hex_3a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothGenericOfIsoStatement
import Definitions.hex_47.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SncBoundaryOfIsoStatement
import Definitions.hex_f5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsOfIsoStatement
import Definitions.hex_1e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.blowPolSt : BlowPolSt := by sorry
