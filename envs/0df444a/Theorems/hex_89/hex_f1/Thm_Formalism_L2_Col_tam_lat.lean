-- Prove2me | Theorems.hex_89.hex_f1.Thm_Formalism_L2_Col_tam_lat
-- name    : Formalism.L2.Col.tam_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:32.8206+00:00
-- url     : https://prove2.me/theorems/89f13245-8723-5e24-b36c-16682e56f840
-- title:
--   Col: tam lat
-- statement:
--   The Col construction uses the tam lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L216-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L216-L224

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ)
variable (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)

theorem Formalism.L2.Col.tam_lat (d₁ : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) :
    Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i d₁)).1.1 (Q.lat (clsD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) d₁)) = d₁.1.L ∧
      Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i d₁)).1.1
        (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (clsD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) d₁))) = d₁.1.Lsh ∧
      ∀ (P : Pr.vT u) y, (tudR W Λ u i (clsD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) d₁)).1.f P y =
        d₁.1.f P ((tamG hc Q (tamMv W Λ u i d₁)).1.1 *ᵥ y) := by sorry
