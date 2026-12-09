-- Prove2me | Theorems.hex_50.hex_c6.Thm_Formalism_L2_Col_clXQ_tgt_of_ev
-- name    : Formalism.L2.Col.clXQ_tgt_of_ev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:59:16.557288+00:00
-- url     : https://prove2.me/theorems/50c67756-2a8d-54ff-88de-d2910ce707ce
-- title:
--   Col: cl XQ tgt of ev
-- statement:
--   The Col construction uses the cl XQ tgt of ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiQ.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiQ.lean#L79-L86

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}

theorem Formalism.L2.Col.clXQ_tgt_of_ev {i : ℕ} {w : rowSG Pr sel mu} {hal : AutY X R i} {hbe : AutY X R (i + 1)}
    (hd : ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → E1at Ch sel mu { cst with A := A', B := B' } i w hal hbe = E1at Ch sel mu cst i w hal hbe)
    (h : TargetEquivarianceLargeDepths Ch sel mu cst i w hal hbe) : TargetEquivarianceAtPrime Ch sel mu cst i w hal hbe := by sorry
