-- Prove2me | Theorems.hex_81.hex_11.Thm_Formalism_L2_Col_thetaOpen_twLevQ
-- name    : Formalism.L2.Col.thetaOpen_twLevQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:43:16.633927+00:00
-- url     : https://prove2.me/theorems/8111967f-4c29-5fac-9267-e84c534c39ae
-- title:
--   Col: theta Open tw Lev Q
-- statement:
--   The Col construction uses the theta Open tw Lev Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThetaOpenTwLevQ.lean#L71-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThetaOpenTwLevQ.lean#L71-L127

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
open Classical
set_option maxHeartbeats 4000000

theorem Formalism.L2.Col.thetaOpen_twLevQ (hc : cst.Ok) (hQg : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (j : ℕ)
    (hh : rowSG Pr sel mu → AutY X R j) : ThetaOpen (twLevQ Ch sel mu cst j hh) := by sorry
