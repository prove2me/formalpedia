-- Prove2me | Theorems.hex_78.hex_d5.Thm_PositivityTheory_Rg_BcB_CG_pTest_slice
-- name    : PositivityTheory.Rg.BcB.CG.pTest_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:22.915624+00:00
-- url     : https://prove2.me/theorems/78d540dd-2563-59ae-9d22-cb40745db120
-- title:
--   CG: p Test slice
-- statement:
--   The CG construction uses the p Test slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L132-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L132-L152

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.pTest_slice (f : InfinitePlace E → G n → ℂ) (hf : ∀ v, VeryCusp (f v)) (χ : GL (Fin n) (Af E) → ℂ) (c : ℂ)
    (F : GA E n → ℂ) (hF : ∀ g, F g = c * (∏ v, f v (gInf v g)) * χ (gFin g)) (hFc : Continuous F)
    (hFs : HasCompactSupport F) (U : Subgroup (GL (Fin n) (Af E))) (hU : IsOpen (U : Set (GL (Fin n) (Af E))))
    (hχU : ∀ u ∈ U, ∀ k, χ (u * k) = χ k ∧ χ (k * u) = χ k)
    (hreg : ∀ d x, χ (gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E n) x (ratGL E n d))) ≠ 0 → IsRegD d) :
    IsTest F ∧ RegSupp F ∧ ∀ v, VCAt v F := by sorry
