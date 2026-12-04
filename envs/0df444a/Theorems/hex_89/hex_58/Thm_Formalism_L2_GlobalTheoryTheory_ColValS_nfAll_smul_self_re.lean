-- Prove2me | Theorems.hex_89.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_nfAll_smul_self_re
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.nfAll_smul_self_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:17.934244+00:00
-- url     : https://prove2.me/theorems/89583850-4c3c-58d4-a686-6d873fc3b287
-- title:
--   Col Val S: nf All smul self re
-- statement:
--   The Col Val S construction uses the nf All smul self re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L51-L54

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
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.nfAll_smul_self_re (lam : ι → DomWeight n) (a : ℂ) (q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    (Formalism.MainNotions.flipTwoThree.nfAll lam (a • q) (a • q)).re = ‖a‖ ^ 2 * (Formalism.MainNotions.flipTwoThree.nfAll lam q q).re := by sorry
