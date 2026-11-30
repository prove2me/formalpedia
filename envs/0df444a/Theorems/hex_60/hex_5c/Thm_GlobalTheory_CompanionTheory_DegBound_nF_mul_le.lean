-- Prove2me | Theorems.hex_60.hex_5c.Thm_GlobalTheory_CompanionTheory_DegBound_nF_mul_le
-- name    : GlobalTheory.CompanionTheory.DegBound.nF_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:54:28.96729+00:00
-- url     : https://prove2.me/theorems/605cbfcc-9f42-5fb7-8727-4ab34e6c20a1
-- title:
--   Deg Bound: n F mul le
-- statement:
--   The Deg Bound construction uses the n F mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L257-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L257-L264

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

theorem GlobalTheory.CompanionTheory.DegBound.nF_mul_le (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (g : Matrix (Fin n) (Fin n) (Ad E))
    (hg : ∀ i j, g i j ∈ intAd E) (B : Matrix (Fin n) (Fin k) (Ad E)) :
    nF ((g * B).map (cW w)) ≤ nF (B.map (cW w)) := by sorry
