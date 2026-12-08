-- Prove2me | Theorems.hex_54.hex_16.Thm_Formalism_L2_Col_ctl_lamXmsym_congr
-- name    : Formalism.L2.Col.ctl_lamXmsym_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:43:40.958903+00:00
-- url     : https://prove2.me/theorems/5416fa30-4da3-56b1-8628-a569891b8365
-- title:
--   Col: ctl lam Xmsym congr
-- statement:
--   The Col construction uses the ctl lam Xmsym congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L179-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L179-L183

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Col.ctl_lamXmsym_congr {κ K : Type} [CommRing κ] [Field K] (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k r t m m' rS : ℕ} (h : r ≤ n)
    (e : m = m') {M : GL (Fin n) κ} (h1 : M ∈ HXmsym κ n k r t m rS h) (h2 : M ∈ HXmsym κ n k r t m' rS h) :
    lamXmsym ψ χ n k r t m rS h ⟨M, h1⟩ = lamXmsym ψ χ n k r t m' rS h ⟨M, h2⟩ := by sorry
