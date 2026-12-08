-- Prove2me | Theorems.hex_75.hex_5d.Thm_Formalism_L2_Col_refKEquiv_of_cpTop
-- name    : Formalism.L2.Col.refKEquiv_of_cpTop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:37:54.965737+00:00
-- url     : https://prove2.me/theorems/755d1e72-84a9-51a1-9e21-719d340e73f4
-- title:
--   Col: ref KEquiv of cp Top
-- statement:
--   The Col construction uses the ref KEquiv of cp Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RefKEquivOfCpTop.lean#L34-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RefKEquivOfCpTop.lean#L34-L65

import Definitions.hex_ff.hex_ed.Def_Formalism_LocalToGlobal_Columns_CpTopEquivOnOf
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_9e.hex_36.Def_Formalism_LocalToGlobal_Columns_RefKEquivOfCpTop
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {hQ : QE sel (mu : Chr X.F X.E X.K) = ∅} {m2 : ℕ} {Am : Amb X} {u : Pr.Word}

theorem Formalism.L2.Col.refKEquiv_of_cpTop (hX : X.Ok) (hPr : Pr.Ok) (hF : FixE (R := R) Λ m2)
    (hY : YbHyp (R := R) sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) u m2 (oneAl Λ sel mu m2 (m2 + 1) le_rfl))
    (h2 : CpTopEquivOn W Ch sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) (chTh W Ch sel mu cst Am u m2)
      (oneAl Λ sel mu m2 (m2 + 1) le_rfl) hY (Λ (m2 + 1 + 1)) (LevQFam.top X.E X.K (R.N (m2 + 1 + 1)) (QE sel (mu : Chr X.F X.E X.K)))) :
    RefKEquiv W Λ Ch sel mu cst hQ m2 Am u (m2 + 1) := by sorry
