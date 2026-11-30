-- Prove2me | Theorems.hex_6d.hex_d4.Thm_GlobalTheory_InvDer_invDer
-- name    : GlobalTheory.InvDer.invDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:24:53.801716+00:00
-- url     : https://prove2.me/theorems/6dd467a9-c709-5c6b-beee-90ec9ba7438d
-- title:
--   Inv Der: inv Der
-- statement:
--   The Inv Der construction uses the inv Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationEqPartialLogCoordsProof.lean#L161-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationEqPartialLogCoordsProof.lean#L161-L195

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_0b.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_MonoVal
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvDer
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.LawLog GlobalTheory.FactorDepth
  GlobalTheory.IsoTriv

theorem GlobalTheory.InvDer.invDer : InvDerSt := by sorry
