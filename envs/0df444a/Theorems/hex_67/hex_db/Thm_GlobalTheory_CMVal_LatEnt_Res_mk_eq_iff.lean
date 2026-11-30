-- Prove2me | Theorems.hex_67.hex_db.Thm_GlobalTheory_CMVal_LatEnt_Res_mk_eq_iff
-- name    : GlobalTheory.CMVal.LatEnt.Res.mk_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:07.412756+00:00
-- url     : https://prove2.me/theorems/67dbfae0-cb86-5dbd-89a6-e77bc7255062
-- title:
--   Res: mk eq iff
-- statement:
--   The Res construction uses the mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralResidueSystemFiniteAdelesMod.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralResidueSystemFiniteAdelesMod.lean#L13-L32

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt GlobalTheory.CMVal.LatEnt.Res
open GlobalTheory.CMVal.PicFin

theorem GlobalTheory.CMVal.LatEnt.Res.mk_eq_iff {E : Type} [Field E] [NumberField E] {N : ℕ} (hN : 0 < N) (z a : intR E) :
    Ideal.Quotient.mk (Ideal.span {(N : intR E)}) z = Ideal.Quotient.mk _ a ↔
      ∀ w, Valued.v (z.1 w - a.1 w) ≤ radN E N w := by sorry
