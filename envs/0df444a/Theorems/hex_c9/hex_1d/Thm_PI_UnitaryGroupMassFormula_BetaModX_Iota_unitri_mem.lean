-- Prove2me | Theorems.hex_c9.hex_1d.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_unitri_mem
-- name    : PI.UnitaryGroupMassFormula.BetaModX.Iota.unitri_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:52:49.369107+00:00
-- url     : https://prove2.me/theorems/c91ddbcb-65b6-56e7-bd7a-a1f538753bc2
-- title:
--   Iota: unitri mem
-- statement:
--   The Iota construction uses the unitri mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L137-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L137-L156

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E]

theorem PI.UnitaryGroupMassFormula.BetaModX.Iota.unitri_mem {M : Type} [AddCommGroup M] [Module (𝓞 E) M] (Q : Submodule (𝓞 E) M) {n : ℕ}
    (ξ : Matrix (Fin n) (Fin n) (𝓞 E)) (h1 : ∀ a b, b < a → ξ a b = 0) (h2 : ∀ a, ξ a a = 1)
    (u : Fin n → M) (b : Fin n) (hb : ∀ b' : Fin n, b' ≤ b → ∑ a, ξ a b' • u a ∈ Q) : u b ∈ Q := by sorry
