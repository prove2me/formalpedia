-- Prove2me | Theorems.hex_ab.hex_8e.Thm_GlobalTheory_GoodIdemTie_coeff_eq_mapDomain
-- name    : GlobalTheory.GoodIdemTie.coeff_eq_mapDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:44:37.106726+00:00
-- url     : https://prove2.me/theorems/ab8e3737-b93b-5429-9773-6775bcfd6138
-- title:
--   Good Idem Tie: coeff eq map Domain
-- statement:
--   The Good Idem Tie construction uses the coeff eq map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqMapDomain.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqMapDomain.lean#L16-L22

import Mathlib
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_15.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.GoodIdemTie
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime

theorem GlobalTheory.GoodIdemTie.coeff_eq_mapDomain (hG : GlobalTheory.Published.GreenCuspidal) (D : D7) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
    (hT : GlobalTheory.DimPartsCompare.TameTie D om) :
    D.ntypes.e0.coeff =
      Finsupp.mapDomain GlobalTheory.DimPartsCompare.pull (GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.goodIdem (H := D.host) om).coeff := by sorry
