-- Prove2me | Theorems.hex_aa.hex_7d.Thm_Formalism_L2_SG_Pf_sig_bound
-- name    : Formalism.L2.SG.Pf.sig_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:16:23.248665+00:00
-- url     : https://prove2.me/theorems/aa7d7b9e-acbd-5ac3-a723-760e43ec8c37
-- title:
--   Pf: sig bound
-- statement:
--   The Pf construction uses the sig bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L396-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L396-L472

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
open Matrix

theorem Formalism.L2.SG.Pf.sig_bound {N p q : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (hG : Formalism.UG.HasSignature G p q)
    {ι : Type} [Fintype ι] (c : ι → Fin N → ℂ) (hc : LinearIndependent ℂ c)
    (hneg : ∀ d : ι → ℂ, (cform G (∑ l, d l • c l) (∑ l, d l • c l)).re ≤ 0) : Fintype.card ι ≤ q := by sorry
