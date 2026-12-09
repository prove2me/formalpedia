-- Prove2me | Theorems.hex_bf.hex_a2.Thm_Formalism_L2_Col_tud_prk
-- name    : Formalism.L2.Col.tud_prk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:48:05.509529+00:00
-- url     : https://prove2.me/theorems/bfa2213f-6abb-58a9-9229-b89828b81fe0
-- title:
--   Col: tud prk
-- statement:
--   The Col construction uses the tud prk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L43-L56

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

theorem Formalism.L2.Col.tud_prk (P : Pr.vT u) (c : cls) (I : Ideal (𝓞 X.E)) (hI : I = P.1.asIdeal) (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((s c).lk P))
    (y : Sp X.E n) (hy : y ∈ Q.lat c ⊔ I • dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)) :
    g (tiePrk hc hPr σ₀ u s Q P c I hI ⟨y, hy⟩) = modP.ext P.1 ((s c).1.kerAt P) g y := by sorry
