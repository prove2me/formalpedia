-- Prove2me | Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_LimV_SliceR_lev_infGL_right
-- name    : GlobalTheory.CompanionTheory.LimV.SliceR.lev_infGL_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:59:45.990811+00:00
-- url     : https://prove2.me/theorems/add67b16-1c1a-5f7f-ab99-571ab2d6de77
-- title:
--   Slice R: lev inf GL right
-- statement:
--   The Slice R construction uses the lev inf GL right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSecondBlockRestriction.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSecondBlockRestriction.lean#L49-L58

import Mathlib
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Theorems.hex_11.hex_ea.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL_right
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.SliceR
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.SliceR.lev_infGL_right (x : GA E r) (g : GA E s) (κ : Kinf E s) (k : Kinf E (r + s))
    (t : GL (Fin (r + s)) (Af E)) :
    lev (Ad E) r s (x, g * infGL E s (Unitary.toUnits κ)) * cf (r + s) k t =
      (lev (Ad E) r s (x, g) * finGL E (r + s) t) *
        infGL E (r + s) (Unitary.toUnits (Slice2.levK E r s κ * k)) := by sorry
