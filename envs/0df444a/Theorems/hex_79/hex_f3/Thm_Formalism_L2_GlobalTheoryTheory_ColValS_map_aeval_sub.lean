-- Prove2me | Theorems.hex_79.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_map_aeval_sub
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.map_aeval_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:21.108148+00:00
-- url     : https://prove2.me/theorems/79f3c1d6-0e47-51a5-a3db-ebddc4cdb001
-- title:
--   Col Val S: map aeval sub
-- statement:
--   The Col Val S construction uses the map aeval sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L17-L23

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.map_aeval_sub (s : K →+* L) (f : (ι × Fin n × Fin n) → MvPolynomial (ι × Fin n × Fin n) K)
    (p : MvPolynomial (ι × Fin n × Fin n) K) :
    MvPolynomial.map s (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun v => MvPolynomial.map s (f v)) (MvPolynomial.map s p) := by sorry
