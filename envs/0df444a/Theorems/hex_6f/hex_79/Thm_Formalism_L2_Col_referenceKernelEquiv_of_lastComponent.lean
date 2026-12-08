-- Prove2me | Theorems.hex_6f.hex_79.Thm_Formalism_L2_Col_referenceKernelEquiv_of_lastComponent
-- name    : Formalism.L2.Col.referenceKernelEquiv_of_lastComponent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:01:07.06511+00:00
-- url     : https://prove2.me/theorems/6f797dc6-6674-5cf7-a4fa-5237a2a22742
-- title:
--   Col: reference Kernel Equiv of last Component
-- statement:
--   The Col construction uses the reference Kernel Equiv of last Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReferenceKernelEquivOfLastComponent.lean#L150-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReferenceKernelEquivOfLastComponent.lean#L150-L180

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (m2 : ℕ) (Am : Amb X) (u : Pr.Word)
variable {Λ sel mu}
variable (Λ sel mu)
variable {W Λ Ch sel mu cst hQ m2 Am u}

theorem Formalism.L2.Col.referenceKernelEquiv_of_lastComponent (hX : X.Ok) (hPr : Pr.Ok) (hF : FixE (R := R) Λ m2)
    (hY : YbHyp (R := R) sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) u m2 (oneAl Λ sel mu m2 (m2 + 1) le_rfl))
    (h1 : Cp1EquivOn W Ch sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) (chTh W Ch sel mu cst Am u m2)
      (oneAl Λ sel mu m2 (m2 + 1) le_rfl) hY) :
    RefKEquiv W Λ Ch sel mu cst hQ m2 Am u m2 := by sorry
