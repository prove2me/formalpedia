-- Prove2me | Theorems.hex_8f.hex_7c.Thm_GlobalTheory_CompanionTheory_TBOne_exists_rational
-- name    : GlobalTheory.CompanionTheory.TBOne.exists_rational
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:23.226487+00:00
-- url     : https://prove2.me/theorems/8f7ca43a-9712-5e39-b272-c35d269efbe4
-- title:
--   TBOne: exists rational
-- statement:
--   The TBOne construction uses the exists rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L235-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L235-L289

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 4000000

theorem GlobalTheory.CompanionTheory.TBOne.exists_rational (AI : LocAinf l P) (LT : LocTied l P AI) (K LL : FinExt l)
    (h1F : (1 : P.R.BdR) ∈ (P.PD K).Fil 0)
    (Yt T Z : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (hse : IsSESLat (Qp := ℚ_[l]) ι π) (hZ : ∀ g x, Z.ρ g x = x) (hdR : IsDR (P.PD K) Yt.ρ)
    (yt : Yt.V) (f : ↥(GK K) → ↥T.L.T) (hf : ∀ g, ι.f (f g : T.V) = Yt.ρ g yt - yt) :
    ∃ w ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) 0, ∀ g : ↥(GK K),
      actVdR (P.PD K) T.ρ g w - w = (f g : T.V) ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) := by sorry
