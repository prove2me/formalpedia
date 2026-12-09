-- Prove2me | Theorems.hex_c6.hex_e6.Thm_Formalism_L2_Col_tud_rep_pr
-- name    : Formalism.L2.Col.tud_rep_pr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:48:09.830035+00:00
-- url     : https://prove2.me/theorems/c6e6c7f4-8049-5a14-86a4-a973e3303e83
-- title:
--   Col: tud rep pr
-- statement:
--   The Col construction uses the tud rep pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L34-L41

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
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
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) {n : ℕ} [NeZero n]
  {cls : Type} (s : cls → DecoSet X.E n (Pr.vT u) Pr.vGs) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)

theorem Formalism.L2.Col.tud_rep_pr (P : Pr.vT u) (c : cls) (z : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c))) :
    modP.rep (tiePr hc hPr σ₀ u s Q P c z) - (tieInv hPr u P * cO X.E (Pr.piT u)) • z.1 ∈ P.1.asIdeal • (s c).1.N := by sorry
