-- Prove2me | Theorems.hex_99.hex_83.Thm_Formalism_L2_Col_tud_lat_move
-- name    : Formalism.L2.Col.tud_lat_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:05:49.798518+00:00
-- url     : https://prove2.me/theorems/99830afe-5575-5345-a1ac-fa5e6fa05800
-- title:
--   Col: tud lat move
-- statement:
--   The Col construction uses the tud lat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnB.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnB.lean#L16-L34

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.tud_lat_move (γ : URat hc n) (g₀ : UF E n × H) (hγ : ratHom hc n γ = g₀.1) (d' d₁ : DecoSet E n ST SG)
    (hg₀ : g₀ • d' = d₁) (P : ST) :
    Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.L = d₁.1.L ∧
      Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.Lsh = d₁.1.Lsh ∧
      ∀ y, d'.1.f P y = d₁.1.f P (((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y) := by sorry
