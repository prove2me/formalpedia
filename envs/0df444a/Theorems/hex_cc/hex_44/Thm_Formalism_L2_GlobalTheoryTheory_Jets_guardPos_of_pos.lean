-- Prove2me | Theorems.hex_cc.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_Jets_guardPos_of_pos
-- name    : Formalism.L2.GlobalTheoryTheory.Jets.guardPos_of_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:19.008602+00:00
-- url     : https://prove2.me/theorems/cc443ff8-ba07-537e-bc08-24396845688f
-- title:
--   Jets: guard Pos of pos
-- statement:
--   The Jets construction uses the guard Pos of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/JetPositivity/DeltaPowTwelveEqDiscr.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/JetPositivity/DeltaPowTwelveEqDiscr.lean#L66-L66

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_f8.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_JetPositivity_DeltaPowTwelveEqDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Jets
open NumberField Formalism.BasicNotions Formalism.MainNotions Classical
variable {R : Ranks} (host : Host R) {LL : Type} [Field LL] [NumberField LL] (embLL : LL →+* ℂ)
  {Tau : Type} [Fintype Tau] (eTau : Tau ≃ R.Psi)
attribute [instance] CurveDat.nf
variable {host embLL eTau}

theorem Formalism.L2.GlobalTheoryTheory.Jets.guardPos_of_pos {x : ℝ} (h : 0 < x) : guardPos x = x := by sorry
