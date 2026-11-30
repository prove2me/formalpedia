-- Prove2me | Theorems.hex_4f.hex_88.Thm_PI_LocMassTypW_leftInv_mul_uMat
-- name    : PI.LocMassTypW.leftInv_mul_uMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:46:09.014264+00:00
-- url     : https://prove2.me/theorems/4f882929-c33b-58d9-9487-958a3eb4aec9
-- title:
--   Loc Mass Typ W: left Inv mul u Mat
-- statement:
--   The Loc Mass Typ W construction uses the left Inv mul u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WField.lean#L108-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WField.lean#L108-L124

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_04.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_TransitiveOverLocalRings
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PI.LocMassTypW.leftInv_mul_uMat {v : HeightOneSpectrum (𝓞 F)} {n r : ℕ}
    (π : Fv F v ⊗[F] E →+* Fv F v) (x : UIdx r → Fv F v ⊗[F] E)
    (A : Matrix (Fin n) (Fin (r + 1)) (Fv F v))
    (hA : ∃ L : Matrix (Fin (r + 1)) (Fin n) (Fv F v), L * A = 1) :
    ∃ L : Matrix (Fin (r + 1)) (Fin n) (Fv F v), L * (A * (uMat v x).map π) = 1 := by sorry
