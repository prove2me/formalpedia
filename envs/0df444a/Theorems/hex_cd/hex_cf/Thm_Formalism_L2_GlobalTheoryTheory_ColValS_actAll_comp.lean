-- Prove2me | Theorems.hex_cd.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_actAll_comp
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.actAll_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:52:02.959158+00:00
-- url     : https://prove2.me/theorems/cdcfba0b-b910-5cbc-bd0f-90128ef6ea81
-- title:
--   Col Val S: act All comp
-- statement:
--   The Col Val S construction uses the act All comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L25-L34

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.ColValS.actAll_comp {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (g h : ι → Matrix (Fin n) (Fin n) K) (p : MvPolynomial (ι × Fin n × Fin n) K) :
    actAll lam g (actAll lam h p) = actAll lam (fun τ => g τ * h τ) p := by sorry
