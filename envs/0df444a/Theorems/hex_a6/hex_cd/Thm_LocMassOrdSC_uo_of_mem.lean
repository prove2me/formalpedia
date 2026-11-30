-- Prove2me | Theorems.hex_a6.hex_cd.Thm_LocMassOrdSC_uo_of_mem
-- name    : LocMassOrdSC.uo_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:51:55.001623+00:00
-- url     : https://prove2.me/theorems/a6cd798b-3766-535a-a8fa-86f2fcc39e05
-- title:
--   Loc Mass Ord SC: uo of mem
-- statement:
--   The Loc Mass Ord SC construction uses the uo of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L87-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L87-L128

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
  (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) (Λ : Set (Fin n → E))

theorem LocMassOrdSC.uo_of_mem {y : HA (Fv F v) σ J}
    (hy : IsPrim v Λ (locF v (y • ratTup (Fv F v) (F0 P))))
    (s0 : S0 (Fv F v) σ J P) (g : HA (Fv F v) σ J) (x : UIdx r → Fv F v ⊗[F] E)
    (hg : ∀ b, lin (Fv F v) σ J g (ratV (F := F) (Fv F v) (F0 P b)) =
      ∑ a, uMat v x a b • ratV (F := F) (Fv F v) (F0 P a))
    (hk : y * ((s0 : HA (Fv F v) σ J) * g) * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v) :
    x ∈ UO (E := E) v r := by sorry
