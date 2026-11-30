-- Prove2me | Theorems.hex_ba.hex_47.Thm_PI_LocMassTypW_cong_lat_iff
-- name    : PI.LocMassTypW.cong_lat_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:45:03.115381+00:00
-- url     : https://prove2.me/theorems/ba47a89d-cef5-5c68-af8c-d088a4fc2db9
-- title:
--   Loc Mass Typ W: cong lat iff
-- statement:
--   The Loc Mass Typ W construction uses the cong lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxGrp.lean#L103-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxGrp.lean#L103-L134

import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}

theorem PI.LocMassTypW.cong_lat_iff (hSD : IsSDLoc σ J v Λ) {r : ℕ} {P : Frame E n r}
    (hP : IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P)))) {g : ℕ} (hg : (g : Fv F v) ≠ 0)
    (u u' : UIdx r → Fv F v ⊗[F] E) :
    (∀ b, ∃ z ∈ latLoc (E := E) v Λ,
      locF v (frU v P u') b - locF v (frU v P u) b = sc (E := E) v (g : Fv F v) • z) ↔
      -u + u' ∈ UOg (E := E) v g r := by sorry
