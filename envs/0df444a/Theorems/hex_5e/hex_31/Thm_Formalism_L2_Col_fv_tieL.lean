-- Prove2me | Theorems.hex_5e.hex_31.Thm_Formalism_L2_Col_fv_tieL
-- name    : Formalism.L2.Col.fv_tieL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:13:47.226521+00:00
-- url     : https://prove2.me/theorems/5e312fa5-1d83-57e5-aa52-717c269c7dcf
-- title:
--   Col: fv tie L
-- statement:
--   The Col construction uses the fv tie L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L106-L119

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
variable (SG : Finset (Pl E)) (c₀ : DiaG E ST)

theorem Formalism.L2.Col.fv_tieL (ha : SepElt ST (cO E π)) (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hyU : y ∈ UAd hc n)
    (d : DecoSet E n ST SG) (hd : decoOfD n ST SG c₀ y = d) (P : ST) (hov : IsOver v P.1) {t : 𝓞 E}
    (htt : cO E π * t - 1 ∈ P.1.asIdeal) (z : Sp E n) (hzL : z ∈ d.1.Lsh)
    (ht : (((bc (prV (E := E) v) y)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)).1 *ᵥ
        fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈ baseDualV hc n ST v) :
    d.1.f P z = (c₀ P).1 * Ideal.Quotient.mk P.1.asIdeal t * rll_psi hc n v h P.1 ⟨_, ht⟩ := by sorry
