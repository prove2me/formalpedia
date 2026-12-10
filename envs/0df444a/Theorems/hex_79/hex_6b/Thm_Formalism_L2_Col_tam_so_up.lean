-- Prove2me | Theorems.hex_79.hex_6b.Thm_Formalism_L2_Col_tam_so_up
-- name    : Formalism.L2.Col.tam_so_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:41:30.712245+00:00
-- url     : https://prove2.me/theorems/796b46e9-9ae1-5ba1-b40e-3f063a156f97
-- title:
--   Col: tam so up
-- statement:
--   The Col construction uses the tam so up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L352-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L352-L357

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
include hX

theorem Formalism.L2.Col.tam_so_up (P : Pr.vT u) (c : StCl W Λ u i) (z : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)))
    (hz : (tudR W Λ u i c).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c z) = 1) :
    Deco.SameOff (Pr.vT u) Pr.vGs (tieEV hc hX hPr u P).1 (tudR W Λ u i c).1
      ((tudR W Λ u i c).upL P (Pr.T u : 𝓞 X.E) (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c z)).1 := by sorry
