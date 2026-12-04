-- Prove2me | Theorems.hex_81.hex_94.Thm_UpperTheory_V_Loc_PstExact_flag
-- name    : UpperTheory.V.Loc.PstExact.flag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:21.666707+00:00
-- url     : https://prove2.me/theorems/8194c84c-4045-5913-ad84-3b430e5d1346
-- title:
--   Pst Exact: flag
-- statement:
--   The Pst Exact construction uses the flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L327-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L327-L356

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
include T

theorem UpperTheory.V.Loc.PstExact.flag {n : ℕ} (r : ↥(Dec (F := E) A) →* GL (Fin n) (Om l))
    (c : Fin n → ↥(Dec (F := E) A) →* GL (Fin 1) (Om l)) (M : GL (Fin n) (Om l))
    (hr : ∀ g i j, j < i → (M * r g * M⁻¹).val i j = 0) (hc : ∀ g i, (M * r g * M⁻¹).val i i = (c i g).val 0 0) :
    (∀ τ J (J' : Fin n → Multiset ℤ), IsJumpsAt P Bw r τ J → (∀ i, IsJumpsAt P Bw (c i) τ (J' i)) → J = ∑ i, J' i) ∧
    (IsPstAt P Bw r → (∀ i, IsPstAt P Bw (c i)) ∧
      ∀ σ, (wdAt P ι Bw h hj r).charPol σ = ∏ i, (wdAt P ι Bw h hj (c i)).charPol σ) := by sorry
