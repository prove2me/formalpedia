-- Prove2me | Theorems.hex_78.hex_cd.Thm_GlobalTheory_SiegLoc_zeta_mem_coeff_of_dvd
-- name    : GlobalTheory.SiegLoc.zeta_mem_coeff_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:07.003748+00:00
-- url     : https://prove2.me/theorems/78cdb6e7-656c-5ad5-a732-fbe055163961
-- title:
--   Sieg Loc: zeta mem coeff of dvd
-- statement:
--   The Sieg Loc construction uses the zeta mem coeff of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicMapLocalization.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicMapLocalization.lean#L11-L23

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_0e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicMapLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.zeta_mem_coeff_of_dvd {F : IntermediateField ℚ ℂ} {a m : ℕ} (hm : m ≠ 0) (h : a ∣ m) (hz : zeta m ∈ F) :
    zeta a ∈ F := by sorry
