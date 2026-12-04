-- Prove2me | Theorems.hex_ad.hex_5f.Thm_Formalism_L2_Col_colLevSym_mid_lam_eq
-- name    : Formalism.L2.Col.colLevSym_mid_lam_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:38.757168+00:00
-- url     : https://prove2.me/theorems/ad5f7fca-5356-52a1-8ea5-75e59a5d1127
-- title:
--   Col: col Lev Sym mid lam eq
-- statement:
--   The Col construction uses the col Lev Sym mid lam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L304-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L304-L316

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']

theorem Formalism.L2.Col.colLevSym_mid_lam_eq {j : ℕ} (h0 : j ≠ 0) (h1 : j + 1 < R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k') (σ₀ : X.K →+* ℂ)
    (M : ↥(colLevSym Ch j w).H) :
    σ₀ (((colLevSym Ch j w).lam M : X.Kˣ) : X.K) =
      Formalism.L2.Forms.lamX (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) (R.N j) R.k R.rS R.t
        (R.m - 1 - j) j (colK_le_N R j) ((M.1 : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by sorry
