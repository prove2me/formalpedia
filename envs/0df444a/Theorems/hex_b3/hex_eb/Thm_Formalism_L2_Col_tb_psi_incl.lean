-- Prove2me | Theorems.hex_b3.hex_eb.Thm_Formalism_L2_Col_tb_psi_incl
-- name    : Formalism.L2.Col.tb_psi_incl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:12:04.849983+00:00
-- url     : https://prove2.me/theorems/b3eb269e-fb4f-59f9-8f18-dbced218b3d6
-- title:
--   Col: tb psi incl
-- statement:
--   The Col construction uses the tb psi incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L21-L36

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
  (h : BasePi ST π)

theorem Formalism.L2.Col.tb_psi_incl {P : Pl E} (hov : IsOver v P) (t : baseDualV hc n ST v) (x : Fin n → E) (r : 𝓞 E)
    (ht : t.1 = fun a => inclE (F := F) (v.adicCompletion F) (x a))
    (hr : algebraMap (𝓞 E) E r = star (algebraMap (𝓞 E) E π) * x (lastIdx n)) :
    rll_psi hc n v h P t = Ideal.Quotient.mk P.asIdeal r := by sorry
