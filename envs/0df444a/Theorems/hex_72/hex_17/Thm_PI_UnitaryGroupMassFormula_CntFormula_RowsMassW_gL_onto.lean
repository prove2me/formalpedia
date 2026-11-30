-- Prove2me | Theorems.hex_72.hex_17.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_onto
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_onto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:54:55.016522+00:00
-- url     : https://prove2.me/theorems/7217f9ad-422d-5b55-a9dd-659400c0cfef
-- title:
--   Rows Mass W: g L onto
-- statement:
--   The Rows Mass W construction uses the g L onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L397-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L397-L441

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_onto {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {f f' : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ f) (hs' : IsSplitF F0 Λ' f')
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (hu' : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ')
    (hX : ∀ x, x ∈ F0.X → (x ∈ Λ ↔ x ∈ Λ'))
    (σ : WbQ D F0 ≃ₗ[D.host.E] WbQ D F0) (hM : Formalism.HermitianLatticesTheory.gmap σ (Mof D F0 Λ) = Mof D F0 Λ') :
    ∀ v' ∈ Λ', ∃ v ∈ Λ, gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 v = v' := by sorry
