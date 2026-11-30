-- Prove2me | Theorems.hex_5e.hex_01.Thm_GlobalTheory_HatNF_RaiseFormula_proj_raising_proj_eq_smul
-- name    : GlobalTheory.HatNF.RaiseFormula.proj_raising_proj_eq_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:00.453751+00:00
-- url     : https://prove2.me/theorems/5e015839-2c75-530c-bbd0-5cad0198ec89
-- title:
--   Raise Formula: proj raising proj eq smul
-- statement:
--   The Raise Formula construction uses the proj raising proj eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProjRaisingProjEqSmul.lean#L68-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProjRaisingProjEqSmul.lean#L68-L95

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjRaisingProjEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RaiseFormula
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem GlobalTheory.HatNF.RaiseFormula.proj_raising_proj_eq_smul (d : Q.NFData P A) (hd : d.Rel) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) (Y : ℂ)
    {ρ ρ' : M.Ty P} (h : M.Up P l ρ ρ') :
    NF.proj d.κ ρ' * d.QQ Y 1 0 * NF.proj d.κ ρ =
      M.xEx P {l} ρ Y • (NF.proj d.κ ρ' * d.SS l * NF.proj d.κ ρ) := by sorry
