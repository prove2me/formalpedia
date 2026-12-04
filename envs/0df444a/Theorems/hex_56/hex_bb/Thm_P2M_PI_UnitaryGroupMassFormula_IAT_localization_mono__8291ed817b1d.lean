-- Prove2me | Theorems.hex_56.hex_bb.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_localization_mono__8291ed817b1d
-- name    : P2M_PI_UnitaryGroupMassFormula_IAT_localization_mono__8291ed817b1d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:48.690479+00:00
-- url     : https://prove2.me/theorems/56bbd99f-3ffe-52ff-8010-0a8f852f2344
-- title:
--   P2 M PI Unitary Group Mass Formula IAT localization mono  8291ed817b1d: P2 M PI Unitary Group Mass Formula IAT localization mono  8291ed817b1d
-- statement:
--   The P2 M PI Unitary Group Mass Formula IAT localization mono  8291ed817b1d construction uses the P2 M PI Unitary Group Mass Formula IAT localization mono  8291ed817b1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntInvOfLoc.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntInvOfLoc.lean#L20-L24

import Definitions.hex_e8.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_NatNotMemPv
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem P2M_PI_UnitaryGroupMassFormula_IAT_localization_mono__8291ed817b1d {E : Type} [Field E] [NumberField E] {n : ℕ} (P : Ideal (𝓞 E)) [P.IsPrime]
    {L M : Submodule (𝓞 E) (Fin n → E)} (h : L ≤ M) : Formalism.HermitianLatticesTheory.localization₂ P L ≤ Formalism.HermitianLatticesTheory.localization₂ P M := by sorry

alias «PI».«UnitaryGroupMassFormula».«IAT».«localization_mono'» := P2M_PI_UnitaryGroupMassFormula_IAT_localization_mono__8291ed817b1d
