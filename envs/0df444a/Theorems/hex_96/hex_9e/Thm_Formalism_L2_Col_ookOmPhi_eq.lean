-- Prove2me | Theorems.hex_96.hex_9e.Thm_Formalism_L2_Col_ookOmPhi_eq
-- name    : Formalism.L2.Col.ookOmPhi_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:21:48.821386+00:00
-- url     : https://prove2.me/theorems/969eb17a-4833-55d8-99b2-826f337941a8
-- title:
--   Col: ook Om Phi eq
-- statement:
--   The Col construction uses the ook Om Phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L33-L41

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)

theorem Formalism.L2.Col.ookOmPhi_eq (c : LocCst X (rowSG Pr sel mu)) (hs : c.sharp = true) (i : ℕ) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    (y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    omPhi Ch sel mu c i P 1 1 y = ookKap Ch sel mu c i P *
      LocE.PhiGS (P := P.1) (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.rS R.r R.t (i + 1) (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) y := by sorry
