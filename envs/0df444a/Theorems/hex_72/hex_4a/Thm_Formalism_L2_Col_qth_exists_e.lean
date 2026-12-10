-- Prove2me | Theorems.hex_72.hex_4a.Thm_Formalism_L2_Col_qth_exists_e
-- name    : Formalism.L2.Col.qth_exists_e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:43:07.225342+00:00
-- url     : https://prove2.me/theorems/724ae5af-4ad7-5a0b-98e0-e06e126c3458
-- title:
--   Col: qth exists e
-- statement:
--   The Col construction uses the qth exists e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThetaOpenTwLevQ.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThetaOpenTwLevQ.lean#L59-L66

import Definitions.hex_81.hex_68.Def_Formalism_LocalToGlobal_Columns_QthConjClose
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Col.qth_exists_e (P : HeightOneSpectrum (𝓞 X.E)) (hq0 : ((qOf P : ℕ) : X.E) ≠ 0) :
    ∃ e : ℕ, WithZero.exp (-(e : ℤ)) ≤ P.valuation X.E ((qOf P : ℕ) : X.E) := by sorry
