-- Prove2me | Theorems.hex_ca.hex_fa.Thm_GlobalTheory_CompanionTheory_DegBound_continuous_fin_part
-- name    : GlobalTheory.CompanionTheory.DegBound.continuous_fin_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:12.173695+00:00
-- url     : https://prove2.me/theorems/cafa4310-2524-5efd-8e09-1d0835db50ca
-- title:
--   Deg Bound: continuous fin part
-- statement:
--   The Deg Bound construction uses the continuous fin part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L276-L286

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.DegBound.continuous_fin_part (hF : MulF) (C : Matrix (Fin n) (Fin k) (Ad E)) :
    Continuous fun x : GA E n => ∑ᶠ w, Real.log (nF (((x⁻¹ : GA E n).val * C).map (cW w))) := by sorry
