-- Prove2me | Theorems.hex_7a.hex_f2.Thm_Formalism_MainNotions_N_ev_and
-- name    : Formalism.MainNotions.N.ev_and
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:05:31.303263+00:00
-- url     : https://prove2.me/theorems/7af25e2c-5fe2-53b1-b35d-a94962443be9
-- title:
--   N: ev and
-- statement:
--   The N construction uses the ev and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L14-L20

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology

theorem Formalism.MainNotions.N.ev_and {eps : ℝ} (Fm : FamP eps) {P Q : ∀ x, Fm.Ix x → Prop}
    (hP : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, P x i) (hQ : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Q x i) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, P x i ∧ Q x i := by sorry
