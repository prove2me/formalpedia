-- Prove2me | Theorems.hex_b3.hex_d9.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_IdxGe_absNorm_den_le
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.absNorm_den_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:29.842509+00:00
-- url     : https://prove2.me/theorems/b3d90669-449e-59ec-bc2a-d423ab399b0a
-- title:
--   Idx Ge: abs Norm den le
-- statement:
--   The Idx Ge construction uses the abs Norm den le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenominatorIndexBound.lean#L38-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenominatorIndexBound.lean#L38-L78

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_11.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.absNorm_den_le (x : K) (d e : 𝓞 K) (hd : d ≠ 0) (hex : (e : K) = (d : K) * x)
    (B : Ideal (𝓞 K)) (hdB : Ideal.span {d} ≤ B) (heB : e ∈ B)
    (hfin : (Submodule.toAddSubgroup (Ideal.span {d})).relIndex (Submodule.toAddSubgroup B) ≠ 0) :
    Ideal.absNorm (den K x) ≤
      (Submodule.toAddSubgroup (Ideal.span {d})).relIndex (Submodule.toAddSubgroup B) := by sorry
