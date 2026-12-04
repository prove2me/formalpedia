-- Prove2me | Theorems.hex_c5.hex_28.Thm_Formalism_L2_Col_til_tmv_decoOfD
-- name    : Formalism.L2.Col.til_tmv_decoOfD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:32.903279+00:00
-- url     : https://prove2.me/theorems/c528e129-2e18-50cb-9b8a-75587f89db09
-- title:
--   Col: til tmv deco Of D
-- statement:
--   The Col construction uses the til tmv deco Of D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L386-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L386-L405

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.til_tmv_decoOfD (hc : CMData F E) {y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hy : y ∈ UAd hc n) {pi : 𝓞 E} (c : DiaG E ST)
    (hcP : ∀ P : ST, ((c P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO E pi))
    (hw : ∀ w : SG, pi - 1 ∈ w.1.asIdeal) :
    decoOfD (n + 1) ST SG c (padA F E n y) = DecoSet.til (ST := ST) pi (decoOf (∅ : Finset (Pl E)) SG y) := by sorry
