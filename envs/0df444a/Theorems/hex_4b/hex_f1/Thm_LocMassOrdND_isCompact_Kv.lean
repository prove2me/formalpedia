-- Prove2me | Theorems.hex_4b.hex_f1.Thm_LocMassOrdND_isCompact_Kv
-- name    : LocMassOrdND.isCompact_Kv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:54:51.270966+00:00
-- url     : https://prove2.me/theorems/4bf1bd7e-e462-5c99-8246-13bef0c7dfdd
-- title:
--   Loc Mass Ord ND: is Compact Kv
-- statement:
--   The Loc Mass Ord ND construction uses the is Compact Kv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/NonDeg.lean#L108-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/NonDeg.lean#L108-L144

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))

theorem LocMassOrdND.isCompact_Kv (Λ : Set (Fin n → E)) (hSD : IsSDLoc σ J v Λ)
    (hFG : (latLoc (E := E) v Λ).FG) : IsCompact (Formalism.L2.SG.TypedSets.Kv σ J Λ v) := by sorry
