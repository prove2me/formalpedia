-- Prove2me | Theorems.hex_62.hex_52.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_map_actAll
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.map_actAll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:28.299066+00:00
-- url     : https://prove2.me/theorems/6252515b-26a9-50ec-92e4-6b4ca00015e0
-- title:
--   Col Val S: map act All
-- statement:
--   The Col Val S construction uses the map act All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L25-L36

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

theorem Formalism.L2.GlobalTheoryTheory.ColValS.map_actAll (s : K →+* L) (lam : ι → DomWeight n) (g : ι → Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (ι × Fin n × Fin n) K) :
    MvPolynomial.map s (Formalism.MainNotions.flipTwoThree.actAll lam g p) =
      Formalism.MainNotions.flipTwoThree.actAll lam (fun τ => (g τ).map s) (MvPolynomial.map s p) := by sorry
