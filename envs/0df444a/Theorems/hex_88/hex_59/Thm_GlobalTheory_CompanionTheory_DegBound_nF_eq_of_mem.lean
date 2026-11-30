-- Prove2me | Theorems.hex_88.hex_59.Thm_GlobalTheory_CompanionTheory_DegBound_nF_eq_of_mem
-- name    : GlobalTheory.CompanionTheory.DegBound.nF_eq_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:54:30.293916+00:00
-- url     : https://prove2.me/theorems/88593b26-c00d-5001-90e3-c346b27a1441
-- title:
--   Deg Bound: n F eq of mem
-- statement:
--   The Deg Bound construction uses the n F eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L266-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L266-L274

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

theorem GlobalTheory.CompanionTheory.DegBound.nF_eq_of_mem (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (x₀ x : GA E n) (hx : x₀⁻¹ * x ∈ intGA E n)
    (C : Matrix (Fin n) (Fin k) (Ad E)) :
    nF (((x₀⁻¹ : GA E n).val * C).map (cW w)) = nF (((x⁻¹ : GA E n).val * C).map (cW w)) := by sorry
