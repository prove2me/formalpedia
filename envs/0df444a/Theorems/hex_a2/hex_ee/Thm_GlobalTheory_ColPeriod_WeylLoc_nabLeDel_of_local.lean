-- Prove2me | Theorems.hex_a2.hex_ee.Thm_GlobalTheory_ColPeriod_WeylLoc_nabLeDel_of_local
-- name    : GlobalTheory.ColPeriod.WeylLoc.nabLeDel_of_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:09.857748+00:00
-- url     : https://prove2.me/theorems/a2ee8d41-1dda-5531-ad5d-e0ed5ef790db
-- title:
--   Weyl Loc: nab Le Del of local
-- statement:
--   The Weyl Loc construction uses the nab Le Del of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NabLeDelOfLocal.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NabLeDelOfLocal.lean#L57-L65

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_7f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NabLeDelOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.WeylLoc
open NumberField IsDedekindDomain MvPolynomial Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.ColPeriod.WeylLoc.nabLeDel_of_local (h : NablaMemDeltaLocallyAtLargePrime) : GlobalTheory.ColPeriod.NabLeDel := by sorry
