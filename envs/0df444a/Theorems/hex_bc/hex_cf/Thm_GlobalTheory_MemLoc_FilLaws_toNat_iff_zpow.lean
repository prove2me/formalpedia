-- Prove2me | Theorems.hex_bc.hex_cf.Thm_GlobalTheory_MemLoc_FilLaws_toNat_iff_zpow
-- name    : GlobalTheory.MemLoc.FilLaws.toNat_iff_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:33:27.525855+00:00
-- url     : https://prove2.me/theorems/bccff149-75f9-5388-aecb-be3233bfc88a
-- title:
--   Fil Laws: to Nat iff zpow
-- statement:
--   The Fil Laws construction uses the to Nat iff zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L17-L29

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_b9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadicStatement
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPowStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilLaws

theorem GlobalTheory.MemLoc.FilLaws.toNat_iff_zpow {R K : Type} [CommRing R] [CommRing K] (ι : R →+* K) (ξ : R) (u : Kˣ)
    (hu : (u : K) = ι ξ) (a : ℤ) (x : K) :
    (∃ y : R, x * ι ξ ^ (-a).toNat = ι (ξ ^ a.toNat * y)) ↔ ∃ y : R, x = ((u ^ a : Kˣ) : K) * ι y := by sorry
