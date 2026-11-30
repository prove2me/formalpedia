-- Prove2me | Theorems.hex_55.hex_01.Thm_PI_UnitaryGroupMassFormula_LevelProdIdx_smul_mem_latSet
-- name    : PI.UnitaryGroupMassFormula.LevelProdIdx.smul_mem_latSet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:39:49.054315+00:00
-- url     : https://prove2.me/theorems/550179b7-3d13-48ef-843c-7542cecd356a
-- title:
--   Level Prod Idx: smul mem lat Set
-- statement:
--   The Level Prod Idx construction uses the smul mem lat Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelProductIndex/ZeroMemLatSet.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelProductIndex/ZeroMemLatSet.lean#L41-L63

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_dd.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_Development
import Definitions.hex_9a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_ZeroMemLatSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LevelProdIdx
open Formalism.UG
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable {R : Type} [CommRing R] [Algebra F R] {O : Subring R} {k : ℕ} {G : Fin k → (Fin n → E)}

theorem PI.UnitaryGroupMassFormula.LevelProdIdx.smul_mem_latSet [NumberField E]
    (hG : ∀ i (o : 𝓞 E), ∃ z : Fin k → ℤ, ∀ l, (o : E) * G i l = ∑ j, z j • G j l)
    {s : E ⊗[F] R} (hs : s ∈ tensInt (F := F) R (intOE E) O) :
    ∀ y : Fin n → E ⊗[F] R, y ∈ latSet R O G → s • y ∈ latSet R O G := by sorry
