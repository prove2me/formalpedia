-- Prove2me | Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
-- name    : PI.VolStabS.IsAdmS.adm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:31:14.333858+00:00
-- url     : https://prove2.me/theorems/8d096585-f4e9-491b-a1cd-336dc2762beb
-- title:
--   Is Adm S: adm
-- statement:
--   The Is Adm S construction uses the adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/VolStabFromSWS.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/VolStabFromSWS.lean#L47-L50

import Mathlib
import Definitions.hex_f1.hex_52.Def_Formalism_PeriodIntegrals_VolFromSW
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
open Formalism.L2.SG.Pf.NcWeil (StabilizerFirstChernCompatibility IsSmoothCc)

theorem PI.VolStabS.IsAdmS.adm {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {M a : ℕ}
    {Φ : (Fin a → Fin M → AF F ⊗[F] E) → ℂ} (h : IsAdmS F E Φ) : IsAdm F E Φ := by sorry
