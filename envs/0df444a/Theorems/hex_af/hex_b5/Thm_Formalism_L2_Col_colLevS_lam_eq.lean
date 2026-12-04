-- Prove2me | Theorems.hex_af.hex_b5.Thm_Formalism_L2_Col_colLevS_lam_eq
-- name    : Formalism.L2.Col.colLevS_lam_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:27.762309+00:00
-- url     : https://prove2.me/theorems/afb595ef-8a61-5162-bdd4-c024c0246d01
-- title:
--   Col: col Lev S lam eq
-- statement:
--   The Col construction uses the col Lev S lam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L53-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L53-L108

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']

theorem Formalism.L2.Col.colLevS_lam_eq {j : ℕ} (hj : j ≤ R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k') (σ₀ : X.K →+* ℂ)
    (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)) (hM : M ∈ (colLevS Ch j w).H) :
    σ₀ (((colLevS Ch j w).lam ⟨M, hM⟩ : X.Kˣ) : X.K) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) (aOf R j) R.t j (skipOf R j)
        ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by sorry
