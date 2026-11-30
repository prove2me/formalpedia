-- Prove2me | Theorems.hex_ba.hex_9b.Thm_PI_VolStabS_intA_smul
-- name    : PI.VolStabS.intA_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:24:06.990496+00:00
-- url     : https://prove2.me/theorems/ba9b9b1e-d4ea-5f3d-bb04-5ede3066e858
-- title:
--   Vol Stab S: int A smul
-- statement:
--   The Vol Stab S construction uses the int A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L91-L95

import Mathlib
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}

theorem PI.VolStabS.intA_smul {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) {z : Fv F v ⊗[F] E}
    (hz : intA b v z) : intA b v (c • z) := by sorry
