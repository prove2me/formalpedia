-- Prove2me | Theorems.hex_bc.hex_93.Thm_Formalism_L2_Col_qth_close_scl
-- name    : Formalism.L2.Col.qth_close_scl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:07:46.266193+00:00
-- url     : https://prove2.me/theorems/bc935ccb-72c0-5510-a30f-237b2abefadb
-- title:
--   Col: qth close scl
-- statement:
--   The Col construction uses the qth close scl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L25-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L25-L63

import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_39.hex_19.Def_Formalism_LocalToGlobal_Columns_QthCloseScl
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)
include hq0

theorem Formalism.L2.Col.qth_close_scl {m : ℕ} (e : ℕ → ℤ) (he : ∀ l, e l = 0 ∨ e l = 1) (W : Sp E m ≃ₗ[E] Sp E m)
    (hW : ∀ i j, P.valuation E ((((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1) i j) ≤ P.valuation E (q : E))
    {x : Sp E m} (hx : x ∈ LocE.sclLat P q m e) : W x ∈ LocE.sclLat P q m e := by sorry
