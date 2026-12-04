-- Prove2me | Theorems.hex_c2.hex_29.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_sum_N_all
-- name    : Formalism.L2.SG.Pf.AllRowsEtOne.sum_N_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:59.863529+00:00
-- url     : https://prove2.me/theorems/c229e2b7-9cb2-5d16-84fc-49036b016a13
-- title:
--   All Rows Et One: sum N all
-- statement:
--   The All Rows Et One construction uses the sum N all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtOne.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtOne.lean#L191-L195

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
variable (hS : Function.Surjective (rhoX X))
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)

theorem Formalism.L2.SG.Pf.AllRowsEtOne.sum_N_all (k : Fin 2) : ∑ c : Fin D.R.r → ZMod (D.host.g k), Nc ψ₀ k (Formalism.CyclotomicNorms.monicOf c) = Zc ψ₀ k := by sorry
