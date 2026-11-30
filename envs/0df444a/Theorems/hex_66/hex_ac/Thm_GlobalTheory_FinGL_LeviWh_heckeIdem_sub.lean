-- Prove2me | Theorems.hex_66.hex_ac.Thm_GlobalTheory_FinGL_LeviWh_heckeIdem_sub
-- name    : GlobalTheory.FinGL.LeviWh.heckeIdem_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:05.763444+00:00
-- url     : https://prove2.me/theorems/66ac30ec-6bb5-585c-b7b1-78bfbd229cbe
-- title:
--   Levi Wh: hecke Idem sub
-- statement:
--   The Levi Wh construction uses the hecke Idem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L50-L54

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {H : Type} [Group H] (U : Subgroup H) [Fintype U] (χ : H → ℂ)

theorem GlobalTheory.FinGL.LeviWh.heckeIdem_sub {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V)
    (W : Subrepresentation τ) (w : W.toSubmodule) :
    ((heckeIdem U χ W.toRepresentation w : W.toSubmodule) : V) = heckeIdem U χ τ w := by sorry
