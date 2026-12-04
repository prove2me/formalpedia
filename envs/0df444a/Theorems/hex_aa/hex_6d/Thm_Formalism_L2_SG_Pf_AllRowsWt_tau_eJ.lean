-- Prove2me | Theorems.hex_aa.hex_6d.Thm_Formalism_L2_SG_Pf_AllRowsWt_tau_eJ
-- name    : Formalism.L2.SG.Pf.AllRowsWt.tau_eJ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:23.658563+00:00
-- url     : https://prove2.me/theorems/aa6dd261-ce5e-5ee6-9d40-f478b5e62713
-- title:
--   All Rows Wt: tau e J
-- statement:
--   The All Rows Wt construction uses the tau e J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L275-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L275-L278

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}

theorem Formalism.L2.SG.Pf.AllRowsWt.tau_eJ (ψ : AddChar (ZMod g) ℂ) (e : MonoidAlgebra ℂ (GL (Fin N) (ZMod g))) (he : e * e = e)
    (hc : ∀ y, e * y = y * e) (hse : conjA e = e) :
    (eJ g N kk s ψ * e).coeff 1 = ((∑ h, Complex.normSq ((eJ g N kk s ψ * e).coeff h) : ℝ) : ℂ) := by sorry
