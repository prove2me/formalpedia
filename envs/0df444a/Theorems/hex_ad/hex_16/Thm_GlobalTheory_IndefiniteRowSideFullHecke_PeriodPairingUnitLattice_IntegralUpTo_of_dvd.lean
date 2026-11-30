-- Prove2me | Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodPairingUnitLattice_IntegralUpTo_of_dvd
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice.IntegralUpTo.of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:35:37.112515+00:00
-- url     : https://prove2.me/theorems/ad167e61-f9ed-4f44-ab6d-5463bdcfe99b
-- title:
--   Integral Up To: of dvd
-- statement:
--   The Integral Up To construction uses the of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodPairingUnitLattice.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodPairingUnitLattice.lean#L31-L37

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
open Formalism.BasicNotions NumberField
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (emb : LL →+* ℂ) (Pl : Rows.Places LL)
  (Λ Λ' : HLat LL) (per : Λ.V → Λ'.V → ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice.IntegralUpTo.of_dvd {n n' : ℕ} (h : IntegralUpTo emb Pl Λ Λ' per n) (hn : n ∣ n') :
    IntegralUpTo emb Pl Λ Λ' per n' := by sorry
