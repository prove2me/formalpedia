-- Prove2me | Theorems.hex_7c.hex_31.Thm_Formalism_L2_Col_twJ_of_close
-- name    : Formalism.L2.Col.twJ_of_close
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:48:56.914569+00:00
-- url     : https://prove2.me/theorems/7c3132b1-a922-5235-a65c-aaae18a47977
-- title:
--   Col: tw J of close
-- statement:
--   The Col construction uses the tw J of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L242-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L242-L321

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.twJ_of_close (sharp : Bool) {j : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∉ Pr.vGs) (hq0 : (qOf P : X.E) ≠ 0)
    (h h' : AutY X R j) (hb : ∀ v, (∀ l, IntAt P (v l)) → ∀ l, IntAt P (h⁻¹ v l))
    (hb' : ∀ v, (∀ l, IntAt P (v l)) → ∀ l, IntAt P (h'⁻¹ v l))
    (he : ∀ v, (∀ l, IntAt P (v l)) → ∀ l, IntAt P ((qOf P : X.E)⁻¹ * (h' v l - h v l))) :
    h⁻¹ * h' ∈ Jat (Pr := Pr) (R := R) sharp j P := by sorry
