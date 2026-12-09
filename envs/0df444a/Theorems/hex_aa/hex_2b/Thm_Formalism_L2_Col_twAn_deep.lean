-- Prove2me | Theorems.hex_aa.hex_2b.Thm_Formalism_L2_Col_twAn_deep
-- name    : Formalism.L2.Col.twAn_deep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:21:41.286551+00:00
-- url     : https://prove2.me/theorems/aa2bc5cc-d359-5017-b596-758009c0d124
-- title:
--   Col: tw An deep
-- statement:
--   The Col construction uses the tw An deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L623-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L623-L716

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.twAn_deep {m2 : ℕ} (hm : R.m = m2 + 2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) (hc : cst.Ok)
    (hA : ∀ i, i < m2 → i + 1 ≤ cst.A) (hB : ∀ i, i < m2 → i + 1 ≤ cst.B)
    (hD : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → i + 1 ≤ cst.D P)
    (hqK : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → (qOf P.1 : X.K) ≠ 0) :
    ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs →
      ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)), TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe →
        E1at Ch sel mu { cst with A := A', B := B' } i P hal hbe = E1at Ch sel mu cst i P hal hbe := by sorry
