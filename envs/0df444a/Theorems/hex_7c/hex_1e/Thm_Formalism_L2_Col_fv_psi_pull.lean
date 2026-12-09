-- Prove2me | Theorems.hex_7c.hex_1e.Thm_Formalism_L2_Col_fv_psi_pull
-- name    : Formalism.L2.Col.fv_psi_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:16:24.712751+00:00
-- url     : https://prove2.me/theorems/7c1e422e-cbf8-5b90-a127-7827132cc24e
-- title:
--   Col: fv psi pull
-- statement:
--   The Col construction uses the fv psi pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L42-L56

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)

theorem Formalism.L2.Col.fv_psi_pull {P : Pl E} (hP : P ∈ ST) (hov : IsOver v P) (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (z : Fin n → E)
    (hz : cO E π • z ∈ Formalism.UG.CS.globLat y (stdLat E n))
    (ht : (((bc (prV (E := E) v) y)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)).1 *ᵥ
        fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈ baseDualV hc n ST v) :
    rll_psi hc n v h P ⟨_, ht⟩ = Ideal.Quotient.mk P.asIdeal (cO E π) * redA P (pullV y z (lastIdx n)) := by sorry
