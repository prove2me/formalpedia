-- Prove2me | Theorems.hex_cd.hex_6f.Thm_GlobalTheory_SplitDegOnePow_pow_dvd_of_mem
-- name    : GlobalTheory.SplitDegOnePow.pow_dvd_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:11:54.907319+00:00
-- url     : https://prove2.me/theorems/cd6fe873-113d-5776-8da9-43f926349646
-- title:
--   Split Deg One Pow: pow dvd of mem
-- statement:
--   The Split Deg One Pow construction uses the pow dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilCharacterSplitDegreeOnePlaceEqExp.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilCharacterSplitDegreeOnePlaceEqExp.lean#L15-L37

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_b0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCastNotMemUnderSq
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_eb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitDegreeOnePlaceEqExp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open NumberField IsDedekindDomain Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDegOnePow
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.SplitDegOnePow.pow_dvd_of_mem (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K))
    (hvI : IsCoprime v.asIdeal I) (hpI : Ideal.span {(p : 𝓞 K)} = v.asIdeal * I) (n : ℕ) (r : ℤ)
    (hr : (r : 𝓞 K) ∈ v.asIdeal ^ n) : (p : ℤ) ^ n ∣ r := by sorry
