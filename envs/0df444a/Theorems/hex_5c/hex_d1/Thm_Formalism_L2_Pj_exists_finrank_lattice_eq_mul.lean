-- Prove2me | Theorems.hex_5c.hex_d1.Thm_Formalism_L2_Pj_exists_finrank_lattice_eq_mul
-- name    : Formalism.L2.Pj.exists_finrank_lattice_eq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:26.222635+00:00
-- url     : https://prove2.me/theorems/5cd1f3ac-5084-543b-95a0-734027677b12
-- title:
--   Pj: exists finrank lattice eq mul
-- statement:
--   The Pj construction uses the exists finrank lattice eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LatPAddRight.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LatPAddRight.lean#L107-L113

import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [instance] LatB.add LatB.free LatB.fin LatB.md
open PointsOfFlagModel
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
variable {T : Tower p Xo c}

theorem Formalism.L2.Pj.exists_finrank_lattice_eq_mul (hN : N3Tower T) {r j : ℕ} (hR : RankTow T r j) {Z : MdlC} (y : Pt T Z) :
    ∃ ρ : ℕ, Module.finrank ℤ (YlatP hN y) = 2 * (Module.finrank ℚ E / 2) * ρ ∧
      (1 ≤ j → j + 1 ≤ r → ρ ≤ j ∧ ρ + j ≤ r) := by sorry
